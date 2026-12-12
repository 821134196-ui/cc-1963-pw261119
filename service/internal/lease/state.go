// Package lease is the Go refinement of the Lean model in lean/Lease/Model.lean.
//
// The state machine core (State) is a pure, single-threaded transcription of
// the Lean definitions.  The concurrent Registry wraps it with a per-shard
// mutex; the tests in state_test.go pin each Lean theorem to the Go branch that
// must preserve it.
//
//	Lean                    Go
//	Lease.epoch             State.Epoch    (wrapping generation counter)
//	Lease.deadline          State.Deadline (monotone fence token)
//	Lease.phase              State.Phase
//	Lease.lastReq            State.LastReq  (idempotency key of last renewal)
//	validRenew               validRenew
//	renew?                   (*State).Renew
//	revoke                   (*State).Revoke
//	expire                   (*State).Expire
package lease

// Phase mirrors Lease.Phase, with one storage-only addition: Free marks a slot
// that has been recycled and must not be delivered to a handle.  Free is never
// produced by the Lean state machine.
type Phase uint8

const (
	Free Phase = iota
	Active
	Revoked
	Expired
)

func (p Phase) String() string {
	switch p {
	case Free:
		return "free"
	case Active:
		return "active"
	case Revoked:
		return "revoked"
	case Expired:
		return "expired"
	}
	return "unknown"
}

// State is the mutable record.  It is exactly 48 bytes: five 8-byte fields plus
// the phase and padding.  One million slots therefore cost 48 MB, well inside
// the 196 MiB budget even with the server, indexes and Go runtime on top.
//
// Gen and TermAt are storage metadata, not part of the Lean model.  Gen is the
// slot generation that makes a recycled handle return NotFound in O(1); TermAt
// is the instant the lease became terminal and drives retention.
type State struct {
	Epoch    uint64
	Deadline uint64
	LastReq  uint64
	TermAt   uint64
	Gen      uint64
	Phase    Phase
	_        [7]byte
}

// View is an exported copy of State for callers that must not mutate it.
type View struct {
	Epoch    uint64
	Deadline uint64
	LastReq  uint64
	Phase    Phase
}

// View returns a copy of the record.
func (s State) View() View {
	return View{Epoch: s.Epoch, Deadline: s.Deadline, LastReq: s.LastReq, Phase: s.Phase}
}

// RenewReq mirrors Lease.Renew.  There is deliberately no tenant clock field:
// Now is stamped by the server when the request is handled.
type RenewReq struct {
	ID       uint64
	Epoch    uint64
	Fence    uint64
	Duration uint64
	// Now is filled in by the Registry from its monotone clock.  A caller-sup-
	// plied value is overwritten.
	Now uint64
}

// Expiry mirrors Lease.Expiry.
type Expiry struct {
	Armed uint64
	Time  uint64
}

// NextEpoch is Lease.nextEpoch.  The epoch wraps to 0 once it would reach
// period, so it lives in [0, period).
func NextEpoch(period, e uint64) uint64 {
	if e+1 < period {
		return e + 1
	}
	return 0
}

// IsReplay is Lease.isReplay.  Replays are recognized only while the lease is
// active, so a terminal lease never reports a replay as success.
func IsReplay(s State, req RenewReq) bool {
	return s.Phase == Active && req.ID == s.LastReq && req.ID != 0
}

// validRenew is Lease.validRenew, transcribed conjunct for conjunct:
// active, non-zero id, epoch and fence match, not yet at the deadline,
// positive duration, and a strict extension.
func validRenew(s State, req RenewReq) bool {
	return s.Phase == Active &&
		req.ID != 0 &&
		req.Epoch == s.Epoch &&
		req.Fence == s.Deadline &&
		req.Now < s.Deadline &&
		req.Duration > 0 &&
		s.Deadline < req.Now+req.Duration
}

// Renew is Lease.renew?.  ok is true when the request was accepted (a fresh
// renewal or an idempotent replay).  On rejection the state is untouched.
func (s *State) Renew(period uint64, req RenewReq) (ok bool) {
	if IsReplay(*s, req) {
		return true
	}
	if !validRenew(*s, req) {
		return false
	}
	s.Epoch = NextEpoch(period, s.Epoch)
	s.Deadline = req.Now + req.Duration
	s.LastReq = req.ID
	return true
}

// Revoke is Lease.revoke.  It advances the epoch (invalidating in-flight
// requests) and is idempotent for terminal records.  TermAt is storage metadata
// owned by the Registry, so Revoke leaves it for the caller to stamp.
func (s *State) Revoke(period uint64) (changed bool) {
	if s.Phase != Active {
		return false
	}
	s.Epoch = NextEpoch(period, s.Epoch)
	s.Phase = Revoked
	return true
}

// Expire is Lease.expire.  The timer fires only for an active lease, only if it
// was armed for the current deadline, and only at or after that deadline.
// TermAt is storage metadata owned by the Registry.
func (s *State) Expire(e Expiry) (changed bool) {
	if s.Phase == Active && e.Armed == s.Deadline && s.Deadline <= e.Time {
		s.Phase = Expired
		return true
	}
	return false
}

// Tick is Lease.tick: expire with a timer armed at the current deadline.
func (s *State) Tick(now uint64) (changed bool) {
	return s.Expire(Expiry{Armed: s.Deadline, Time: now})
}
