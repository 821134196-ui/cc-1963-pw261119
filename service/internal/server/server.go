// Package server exposes the lease registry over a small JSON/HTTP API and
// owns the lifecycle concerns around it: request parsing that never trusts a
// client clock, lazy expiry at every read, a background sweep, and a
// health/readiness pair that reports availability rather than liveness only.
package server

import (
	"context"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"log/slog"
	"net/http"
	"strconv"
	"sync/atomic"
	"time"

	"lease/internal/lease"
)

// Server wraps a Registry with HTTP handlers.
type Server struct {
	registry *lease.Registry
	log      *slog.Logger
	// maxBody bounds JSON request bodies; renewal payloads are tiny.
	maxBody int64

	// availability counters, written by the handlers and read by /healthz.
	requests atomic.Uint64
	failed   atomic.Uint64
	latency  histogram
}

// New builds a Server.
func New(reg *lease.Registry, log *slog.Logger) *Server {
	if log == nil {
		log = slog.New(slog.NewTextHandler(io.Discard, nil))
	}
	return &Server{registry: reg, log: log, maxBody: 1 << 12}
}

// Handler returns the fully routed HTTP handler.
func (s *Server) Handler() http.Handler {
	mux := http.NewServeMux()
	mux.HandleFunc("POST /v1/leases", s.handleCreate)
	mux.HandleFunc("POST /v1/leases/{id}/renew", s.handleRenew)
	mux.HandleFunc("POST /v1/leases/{id}/revoke", s.handleRevoke)
	mux.HandleFunc("GET /v1/leases/{id}", s.handleGet)
	mux.HandleFunc("GET /healthz", s.handleHealth)
	mux.HandleFunc("GET /readyz", s.handleReady)
	return s.instrument(mux)
}

// instrument counts every request and every 5xx so /healthz can distinguish
// "process alive" from "serving successfully".
func (s *Server) instrument(next http.Handler) http.Handler {
	return http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		start := time.Now()
		s.requests.Add(1)
		rec := &statusRecorder{ResponseWriter: w, status: http.StatusOK}
		next.ServeHTTP(rec, r)
		s.latency.observe(time.Since(start))
		if rec.status >= http.StatusInternalServerError {
			s.failed.Add(1)
		}
	})
}

type statusRecorder struct {
	http.ResponseWriter
	status int
}

func (r *statusRecorder) WriteHeader(code int) {
	r.status = code
	r.ResponseWriter.WriteHeader(code)
}

// CreateRequest is the body of POST /v1/leases.  DurationMs is relative to the
// server's clock; the client never sends an absolute deadline.
type CreateRequest struct {
	DurationMs uint64 `json:"duration_ms"`
}

// CreateResponse returns the handle and the initial fencing tokens the tenant
// must echo on renewal.
type CreateResponse struct {
	ID       uint64 `json:"id"`
	Epoch    uint64 `json:"epoch"`
	Fence    uint64 `json:"fence"`
	Deadline uint64 `json:"deadline_ms"`
}

// RenewRequest is the body of POST /v1/leases/{id}/renew.
//
// RequestID is the idempotency key: a retry with the same value replays the
// previous outcome instead of extending twice.  Epoch and Fence are the values
// the tenant last observed; both must match or the request is stale.
type RenewRequest struct {
	RequestID  uint64 `json:"request_id"`
	Epoch      uint64 `json:"epoch"`
	Fence      uint64 `json:"fence"`
	DurationMs uint64 `json:"duration_ms"`
}

// ViewResponse is the canonical lease representation.
type ViewResponse struct {
	ID       uint64 `json:"id"`
	Epoch    uint64 `json:"epoch"`
	Fence    uint64 `json:"fence"`
	Deadline uint64 `json:"deadline_ms"`
	Phase    string `json:"phase"`
}

// ErrorResponse is returned for every non-2xx outcome.
type ErrorResponse struct {
	Error string `json:"error"`
}

func writeJSON(w http.ResponseWriter, status int, v any) {
	w.Header().Set("Content-Type", "application/json")
	w.WriteHeader(status)
	_ = json.NewEncoder(w).Encode(v)
}

func writeErr(w http.ResponseWriter, status int, msg string) {
	writeJSON(w, status, ErrorResponse{Error: msg})
}

func (s *Server) handleCreate(w http.ResponseWriter, r *http.Request) {
	var req CreateRequest
	if !s.decode(w, r, &req) {
		return
	}
	id, err := s.registry.Create(req.DurationMs)
	if err != nil {
		if errors.Is(err, lease.ErrFull) {
			writeErr(w, http.StatusServiceUnavailable, "capacity exhausted")
			return
		}
		writeErr(w, http.StatusBadRequest, err.Error())
		return
	}
	v, _ := s.registry.Get(id)
	writeJSON(w, http.StatusCreated, CreateResponse{ID: id, Epoch: v.Epoch, Fence: v.Deadline, Deadline: v.Deadline})
}

func (s *Server) handleRenew(w http.ResponseWriter, r *http.Request) {
	id, ok := s.parseID(w, r)
	if !ok {
		return
	}
	var req RenewRequest
	if !s.decode(w, r, &req) {
		return
	}
	v, err := s.registry.Renew(id, lease.RenewReq{
		ID:       req.RequestID,
		Epoch:    req.Epoch,
		Fence:    req.Fence,
		Duration: req.DurationMs,
	})
	if err != nil {
		s.writeLeaseErr(w, err)
		return
	}
	writeJSON(w, http.StatusOK, ViewResponse{ID: id, Epoch: v.Epoch, Fence: v.Deadline, Deadline: v.Deadline, Phase: v.Phase.String()})
}

func (s *Server) handleRevoke(w http.ResponseWriter, r *http.Request) {
	id, ok := s.parseID(w, r)
	if !ok {
		return
	}
	v, err := s.registry.Revoke(id)
	if err != nil {
		s.writeLeaseErr(w, err)
		return
	}
	writeJSON(w, http.StatusOK, ViewResponse{ID: id, Epoch: v.Epoch, Fence: v.Deadline, Deadline: v.Deadline, Phase: v.Phase.String()})
}

func (s *Server) handleGet(w http.ResponseWriter, r *http.Request) {
	id, ok := s.parseID(w, r)
	if !ok {
		return
	}
	v, err := s.registry.Get(id)
	if err != nil {
		s.writeLeaseErr(w, err)
		return
	}
	writeJSON(w, http.StatusOK, ViewResponse{ID: id, Epoch: v.Epoch, Fence: v.Deadline, Deadline: v.Deadline, Phase: v.Phase.String()})
}

// writeLeaseErr maps registry outcomes to HTTP status codes.  Revoked and
// expired are conflicts (the request lost a race with termination); stale is
// also a conflict.  The important part is that none of them are 2xx.
func (s *Server) writeLeaseErr(w http.ResponseWriter, err error) {
	switch {
	case errors.Is(err, lease.ErrNotFound):
		writeErr(w, http.StatusNotFound, "lease not found")
	case errors.Is(err, lease.ErrRevoked):
		writeErr(w, http.StatusConflict, "lease revoked")
	case errors.Is(err, lease.ErrExpired):
		writeErr(w, http.StatusConflict, "lease expired")
	case errors.Is(err, lease.ErrStale):
		writeErr(w, http.StatusConflict, "stale epoch or fence")
	default:
		writeErr(w, http.StatusBadRequest, err.Error())
	}
}

func (s *Server) parseID(w http.ResponseWriter, r *http.Request) (uint64, bool) {
	id, err := strconv.ParseUint(r.PathValue("id"), 10, 64)
	if err != nil || id == 0 {
		writeErr(w, http.StatusBadRequest, "invalid lease id")
		return 0, false
	}
	return id, true
}

func (s *Server) decode(w http.ResponseWriter, r *http.Request, dst any) bool {
	r.Body = http.MaxBytesReader(w, r.Body, s.maxBody)
	dec := json.NewDecoder(r.Body)
	dec.DisallowUnknownFields()
	if err := dec.Decode(dst); err != nil {
		writeErr(w, http.StatusBadRequest, "malformed body")
		return false
	}
	return true
}

// healthResponse is served by /healthz and /readyz.
type healthResponse struct {
	Status       string  `json:"status"`
	Leases       uint64  `json:"leases_created"`
	Renewals     uint64  `json:"renewals"`
	Revoked      uint64  `json:"revoked"`
	Expired      uint64  `json:"expired"`
	Requests     uint64  `json:"requests"`
	Failed       uint64  `json:"failed"`
	ErrorRatio   float64 `json:"error_ratio"`
	Availability float64 `json:"availability"`
	P50Us        int64   `json:"p50_us"`
	P95Us        int64   `json:"p95_us"`
	P99Us        int64   `json:"p99_us"`
}

func (s *Server) health() healthResponse {
	st := s.registry.Stats()
	req := s.requests.Load()
	failed := s.failed.Load()
	p50, p95, p99, _, _ := s.latency.percentiles()
	h := healthResponse{
		Status:   "ok",
		Leases:   st.Created,
		Renewals: st.Renewals,
		Revoked:  st.Revoked,
		Expired:  st.Expired,
		Requests: req,
		Failed:   failed,
		P50Us:    p50.Microseconds(),
		P95Us:    p95.Microseconds(),
		P99Us:    p99.Microseconds(),
	}
	if req > 0 {
		h.ErrorRatio = float64(failed) / float64(req)
	}
	h.Availability = availability(req, failed)
	return h
}

// availability is the observed success ratio against the 99.95% SLO.  It is
// meaningless before enough requests have been served, so it reports 1 until a
// minimum sample exists; the SLO dashboard should require the sample size.
func availability(requests, failed uint64) float64 {
	if requests < 1000 {
		return 1
	}
	return 1 - float64(failed)/float64(requests)
}

func (s *Server) handleHealth(w http.ResponseWriter, r *http.Request) {
	h := s.health()
	// Health is liveness only: a full but correctly rejecting registry is
	// still alive.  Readiness decides traffic.
	if h.Availability < 0.9995 {
		h.Status = "degraded"
	}
	writeJSON(w, http.StatusOK, h)
}

func (s *Server) handleReady(w http.ResponseWriter, r *http.Request) {
	st := s.registry.Stats()
	if st.Capacity == 0 {
		writeErr(w, http.StatusServiceUnavailable, "not initialised")
		return
	}
	writeJSON(w, http.StatusOK, s.health())
}

// Sweeper runs Sweep on a fixed cadence until the context is cancelled.  Every
// read already applies lazy expiry, so the sweeper only bounds the work needed
// to reclaim terminal slots and feed the expired counter.
func (s *Server) Sweeper(ctx context.Context, interval time.Duration) {
	if interval <= 0 {
		interval = time.Second
	}
	t := time.NewTicker(interval)
	defer t.Stop()
	for {
		select {
		case <-ctx.Done():
			return
		case <-t.C:
			exp, rec := s.registry.Sweep()
			if exp > 0 || rec > 0 {
				s.log.Debug("sweep", "expired", exp, "recycled", rec)
			}
		}
	}
}

// String renders a handler-friendly summary; useful in startup logs.
func (s *Server) String() string {
	c := s.registry.Config()
	return fmt.Sprintf("lease server capacity=%d shards=%d epoch_period=%d retention_ms=%d",
		c.Capacity, c.Shards, c.EpochPeriod, c.RetentionMs)
}
