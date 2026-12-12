package server

import (
	"bytes"
	"context"
	"encoding/json"
	"net/http"
	"net/http/httptest"
	"strings"
	"testing"
	"time"

	"lease/internal/lease"
)

func newTestServer(t *testing.T) (*Server, *httptest.Server, *lease.Clock) {
	t.Helper()
	var now int64 = 1_000_000
	clock := lease.NewManualClock(func() int64 { return now })
	cfg := lease.DefaultConfig()
	cfg.Capacity = 64
	cfg.Shards = 4
	cfg.RetentionMs = 0
	reg, err := lease.NewRegistry(cfg, clock)
	if err != nil {
		t.Fatalf("NewRegistry: %v", err)
	}
	s := New(reg, nil)
	ts := httptest.NewServer(s.Handler())
	t.Cleanup(ts.Close)
	return s, ts, clock
}

func post(t *testing.T, url string, body any) *http.Response {
	t.Helper()
	b, _ := json.Marshal(body)
	resp, err := http.Post(url, "application/json", bytes.NewReader(b))
	if err != nil {
		t.Fatalf("POST %s: %v", url, err)
	}
	return resp
}

func get(t *testing.T, url string) *http.Response {
	t.Helper()
	resp, err := http.Get(url)
	if err != nil {
		t.Fatalf("GET %s: %v", url, err)
	}
	return resp
}

func decodeBody[T any](t *testing.T, resp *http.Response) T {
	t.Helper()
	defer resp.Body.Close()
	var out T
	if err := json.NewDecoder(resp.Body).Decode(&out); err != nil {
		t.Fatalf("decode: %v", err)
	}
	return out
}

func TestCreateRenewRevokeFlow(t *testing.T) {
	_, ts, clock := newTestServer(t)

	resp := post(t, ts.URL+"/v1/leases", CreateRequest{DurationMs: 1000})
	if resp.StatusCode != http.StatusCreated {
		t.Fatalf("create status = %d", resp.StatusCode)
	}
	created := decodeBody[CreateResponse](t, resp)
	if created.Deadline != 1_001_000 || created.Epoch != 0 || created.ID == 0 {
		t.Fatalf("unexpected create response %+v", created)
	}

	clock.SetOffset(500)
	url := ts.URL + "/v1/leases/" + itoa(created.ID) + "/renew"
	resp = post(t, url, RenewRequest{RequestID: 1, Epoch: created.Epoch, Fence: created.Fence, DurationMs: 2000})
	if resp.StatusCode != http.StatusOK {
		t.Fatalf("renew status = %d", resp.StatusCode)
	}
	renewed := decodeBody[ViewResponse](t, resp)
	if renewed.Deadline != 1_002_500 || renewed.Epoch != 1 || renewed.Phase != "active" {
		t.Fatalf("unexpected renew response %+v", renewed)
	}

	// A stale retry echoes the original fence: 409.
	resp = post(t, url, RenewRequest{RequestID: 2, Epoch: created.Epoch, Fence: created.Fence, DurationMs: 2000})
	if resp.StatusCode != http.StatusConflict {
		t.Fatalf("stale renew status = %d, want 409", resp.StatusCode)
	}
	var er ErrorResponse
	er = decodeBody[ErrorResponse](t, resp)
	if !strings.Contains(er.Error, "stale") {
		t.Fatalf("stale error = %q", er.Error)
	}

	resp = post(t, ts.URL+"/v1/leases/"+itoa(created.ID)+"/revoke", nil)
	if resp.StatusCode != http.StatusOK {
		t.Fatalf("revoke status = %d", resp.StatusCode)
	}
	revoked := decodeBody[ViewResponse](t, resp)
	if revoked.Phase != "revoked" {
		t.Fatalf("phase = %q", revoked.Phase)
	}

	// Late renewal after revocation: 409, not 200.
	resp = post(t, url, RenewRequest{RequestID: 3, Epoch: renewed.Epoch, Fence: renewed.Fence, DurationMs: 100})
	if resp.StatusCode != http.StatusConflict {
		t.Fatalf("post-revoke renew status = %d, want 409", resp.StatusCode)
	}
}

func TestRenewAtDeadlineReturnsConflict(t *testing.T) {
	_, ts, clock := newTestServer(t)
	created := decodeBody[CreateResponse](t, post(t, ts.URL+"/v1/leases", CreateRequest{DurationMs: 1000}))
	clock.Observe(created.Deadline)
	url := ts.URL + "/v1/leases/" + itoa(created.ID) + "/renew"
	resp := post(t, url, RenewRequest{RequestID: 1, Epoch: created.Epoch, Fence: created.Fence, DurationMs: 1000})
	if resp.StatusCode != http.StatusConflict {
		t.Fatalf("renew at deadline status = %d, want 409", resp.StatusCode)
	}
	var er ErrorResponse
	er = decodeBody[ErrorResponse](t, resp)
	if !strings.Contains(er.Error, "expired") {
		t.Fatalf("error = %q, want expired", er.Error)
	}
}

func TestMalformedBodyRejected(t *testing.T) {
	_, ts, _ := newTestServer(t)
	resp, err := http.Post(ts.URL+"/v1/leases", "application/json", strings.NewReader(`{"duration_ms": "soon"}`))
	if err != nil {
		t.Fatal(err)
	}
	if resp.StatusCode != http.StatusBadRequest {
		t.Fatalf("status = %d, want 400", resp.StatusCode)
	}
	resp.Body.Close()

	// Unknown fields are rejected so a client cannot silently smuggle a clock.
	resp, err = http.Post(ts.URL+"/v1/leases", "application/json",
		strings.NewReader(`{"duration_ms": 10, "now_ms": 999999999}`))
	if err != nil {
		t.Fatal(err)
	}
	if resp.StatusCode != http.StatusBadRequest {
		t.Fatalf("unknown-field status = %d, want 400", resp.StatusCode)
	}
	resp.Body.Close()
}

func TestUnknownLeaseIs404(t *testing.T) {
	_, ts, _ := newTestServer(t)
	resp := post(t, ts.URL+"/v1/leases/12345/renew",
		RenewRequest{RequestID: 1, Epoch: 0, Fence: 0, DurationMs: 10})
	if resp.StatusCode != http.StatusNotFound {
		t.Fatalf("status = %d, want 404", resp.StatusCode)
	}
	resp.Body.Close()
	resp = get(t, ts.URL+"/v1/leases/notanumber")
	if resp.StatusCode != http.StatusBadRequest {
		t.Fatalf("bad id status = %d, want 400", resp.StatusCode)
	}
	resp.Body.Close()
}

func TestIdempotentRenewOverHTTP(t *testing.T) {
	_, ts, clock := newTestServer(t)
	created := decodeBody[CreateResponse](t, post(t, ts.URL+"/v1/leases", CreateRequest{DurationMs: 1000}))
	clock.SetOffset(100)
	url := ts.URL + "/v1/leases/" + itoa(created.ID) + "/renew"
	req := RenewRequest{RequestID: 42, Epoch: created.Epoch, Fence: created.Fence, DurationMs: 2000}

	first := decodeBody[ViewResponse](t, post(t, url, req))
	second := decodeBody[ViewResponse](t, post(t, url, req))
	if first.Deadline != second.Deadline {
		t.Fatalf("replay changed deadline: %d vs %d", first.Deadline, second.Deadline)
	}
	if first.Deadline != 1_002_100 {
		t.Fatalf("deadline = %d, want 1002100", first.Deadline)
	}
}

func TestHealthAndReady(t *testing.T) {
	_, ts, _ := newTestServer(t)
	h := decodeBody[healthResponse](t, get(t, ts.URL+"/healthz"))
	if h.Status != "ok" {
		t.Fatalf("status = %q", h.Status)
	}
	r := decodeBody[healthResponse](t, get(t, ts.URL+"/readyz"))
	if r.Availability != 1 {
		t.Fatalf("availability = %v", r.Availability)
	}
}

func TestAvailabilityRatio(t *testing.T) {
	// 1 failure in 1000 is the SLO boundary: 99.9% < 99.95%.
	if got := availability(1000, 1); got >= 0.9995 {
		t.Fatalf("availability(1000,1) = %v, want below SLO", got)
	}
	// One failure in a million is 99.9999%, inside the SLO.
	if got := availability(1_000_000, 1); got < 0.9995 {
		t.Fatalf("availability(1e6,1) = %v, want at or above SLO", got)
	}
	if got := availability(10, 10); got != 1 {
		t.Fatalf("warm-up availability = %v, want 1", got)
	}
}

func TestSweeperStopsOnCancel(t *testing.T) {
	s, _, _ := newTestServer(t)
	ctx, cancel := context.WithCancel(context.Background())
	done := make(chan struct{})
	go func() { s.Sweeper(ctx, time.Millisecond); close(done) }()
	cancel()
	select {
	case <-done:
	case <-time.After(time.Second):
		t.Fatal("sweeper did not stop")
	}
}

// itoa avoids importing strconv in tests just for ids.
func itoa(v uint64) string {
	if v == 0 {
		return "0"
	}
	var buf [20]byte
	i := len(buf)
	for v > 0 {
		i--
		buf[i] = byte('0' + v%10)
		v /= 10
	}
	return string(buf[i:])
}
