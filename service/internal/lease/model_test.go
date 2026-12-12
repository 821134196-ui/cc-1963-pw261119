package lease

import "testing"

// The tests in this file pair each Go branch with the Lean theorem of the same
// name.  If a branch is changed so that a theorem stops holding, one of these
// fails; the Lean proof then documents what the branch must restore.

func active(deadline uint64, epoch, lastReq uint64) State {
	return State{Epoch: epoch, Deadline: deadline, LastReq: lastReq, Phase: Active}
}

// Lean: renew_deadline_gt — an accepted fresh renewal strictly extends.
func TestRenewStrictlyExtends(t *testing.T) {
	s := active(50, 3, 0)
	if !s.Renew(1<<32, RenewReq{ID: 1, Epoch: 3, Fence: 50, Now: 40, Duration: 30}) {
		t.Fatal("expected renewal to be accepted")
	}
	if s.Deadline != 70 {
		t.Fatalf("deadline = %d, want 70", s.Deadline)
	}
	if s.Epoch != 4 {
		t.Fatalf("epoch = %d, want 4", s.Epoch)
	}
}

// Lean: renew_deadline_eq — the new deadline is server-now + duration; the
// caller cannot smuggle in its own clock reading beyond Now, which the Registry
// overwrites.
func TestRenewDeadlineUsesServerNow(t *testing.T) {
	s := active(100, 0, 0)
	s.Renew(1<<32, RenewReq{ID: 9, Fence: 100, Now: 10, Duration: 150})
	if s.Deadline != 160 {
		t.Fatalf("deadline = %d, want 160", s.Deadline)
	}
	if s.LastReq != 9 {
		t.Fatalf("lastReq = %d, want 9", s.LastReq)
	}
}

// Lean: late_renew_rejected and renew_at_deadline_rejected — at or after the
// deadline no renewal is accepted.
func TestRenewAtOrAfterDeadlineRejected(t *testing.T) {
	for _, now := range []uint64{100, 101, 1000} {
		s := active(100, 0, 0)
		if s.Renew(1<<32, RenewReq{ID: 1, Epoch: 0, Fence: 100, Now: now, Duration: 50}) {
			t.Fatalf("now=%d: renewal accepted at/after deadline", now)
		}
		if s.Deadline != 100 {
			t.Fatalf("now=%d: rejected renewal mutated deadline to %d", now, s.Deadline)
		}
	}
}

// Lean: boundary_same_instant — at the exact deadline instant renewal is
// rejected while expiry fires.  The boundary is half-open on the renewal side
// and closed on the timer side.
func TestBoundarySameInstant(t *testing.T) {
	s := active(100, 0, 0)
	if s.Renew(1<<32, RenewReq{ID: 1, Fence: 100, Now: 100, Duration: 50}) {
		t.Fatal("renewal at deadline must be rejected")
	}
	if !s.Tick(100) {
		t.Fatal("tick at deadline must expire")
	}
	if s.Phase != Expired {
		t.Fatalf("phase = %v, want expired", s.Phase)
	}
}

// Lean: stale_fence_rejected — a request echoing an older deadline is rejected.
func TestStaleFenceRejected(t *testing.T) {
	s := active(100, 7, 0)
	// The tenant still thinks the deadline is 90 (e.g. from before an earlier
	// renewal) and echoes epoch 7.
	if s.Renew(1<<32, RenewReq{ID: 2, Epoch: 7, Fence: 90, Now: 50, Duration: 60}) {
		t.Fatal("stale fence must be rejected")
	}
	if s.Deadline != 100 {
		t.Fatalf("deadline changed to %d", s.Deadline)
	}
}

// Lean: stale_fence_rejected / renew_fence_closes_wrap — a stale request is
// rejected even when the epoch has wrapped back to the same value.
func TestStaleFenceRejectedAfterEpochWrap(t *testing.T) {
	const period = 4
	s := active(100, period-1, 0)
	// Three renewals bring the epoch from 3 -> 0 (wrap) -> 1 -> 2.
	reqs := []RenewReq{
		{ID: 1, Epoch: 3, Fence: 100, Now: 10, Duration: 100},
		{ID: 2, Epoch: 0, Fence: 110, Now: 20, Duration: 100},
		{ID: 3, Epoch: 1, Fence: 120, Now: 30, Duration: 100},
	}
	for _, req := range reqs {
		if !s.Renew(period, req) {
			t.Fatalf("renewal %d rejected", req.ID)
		}
	}
	// After three more renewals from epoch 3 the epoch really did wrap.
	if s.Epoch != 2 {
		t.Fatalf("epoch = %d, want 2", s.Epoch)
	}
	if s.Deadline != 130 {
		t.Fatalf("deadline = %d, want 130", s.Deadline)
	}
	// A tenant that cached (epoch=3, fence=100) before the first renewal now
	// has a matching epoch only after the wrap would return to 3; construct it
	// explicitly: epoch 2 is current, so an epoch-3 request is merely stale on
	// the epoch.  The stronger case: drive to the wrap and submit the cached
	// request.
	const period2 = 3
	s2 := active(100, 2, 0)
	// epoch: 2 -> 0 (wrap) -> 1, two renewals.
	if !s2.Renew(period2, RenewReq{ID: 1, Epoch: 2, Fence: 100, Now: 10, Duration: 100}) {
		t.Fatal("wrap renewal 1 rejected")
	}
	if !s2.Renew(period2, RenewReq{ID: 2, Epoch: 0, Fence: 110, Now: 20, Duration: 100}) {
		t.Fatal("wrap renewal 2 rejected")
	}
	if s2.Epoch != 1 {
		t.Fatalf("epoch = %d, want 1", s2.Epoch)
	}
	// Craft a cached request whose epoch happens to match the current epoch but
	// whose fence is the original deadline.  It must be rejected on the fence.
	if s2.Renew(period2, RenewReq{ID: 3, Epoch: 1, Fence: 100, Now: 30, Duration: 100}) {
		t.Fatal("request with wrapped epoch but stale fence must be rejected")
	}
	if s2.Deadline != 120 {
		t.Fatalf("deadline mutated to %d", s2.Deadline)
	}
}

// Lean: no_double_extend — a retry carrying the same fence cannot extend twice.
// The second submission is either a replay (state unchanged) or rejected.
func TestNoDoubleExtendWithSameFence(t *testing.T) {
	s := active(100, 0, 0)
	first := RenewReq{ID: 1, Epoch: 0, Fence: 100, Now: 10, Duration: 150}
	if !s.Renew(1<<32, first) {
		t.Fatal("first renewal rejected")
	}
	deadline := s.Deadline // 160

	// A different request id with the same stale fence: rejected.
	second := RenewReq{ID: 2, Epoch: 1, Fence: 100, Now: 20, Duration: 50}
	if s.Renew(1<<32, second) {
		t.Fatal("second renewal with the same fence must be rejected")
	}
	if s.Deadline != deadline {
		t.Fatalf("deadline = %d, want %d", s.Deadline, deadline)
	}

	// An exact replay of the first request: succeeds idempotently, no change.
	if !s.Renew(1<<32, first) {
		t.Fatal("replay must succeed")
	}
	if s.Deadline != deadline {
		t.Fatalf("replay changed deadline to %d", s.Deadline)
	}
}

// Lean: renewal_beats_old_expiry — after a renewal, a timer armed for the old
// deadline is inert, whatever instant it fires at.
func TestRenewalBeatsOldExpiry(t *testing.T) {
	s := active(100, 0, 0)
	if !s.Renew(1<<32, RenewReq{ID: 1, Fence: 100, Now: 90, Duration: 100}) {
		t.Fatal("renewal rejected")
	}
	if s.Deadline != 190 {
		t.Fatalf("deadline = %d, want 190", s.Deadline)
	}
	for _, at := range []uint64{100, 101, 150, 189, 190, 1000} {
		if s.Expire(Expiry{Armed: 100, Time: at}) {
			t.Fatalf("old timer armed at 100 fired at %d", at)
		}
		if s.Phase != Active {
			t.Fatalf("phase changed to %v by old timer", s.Phase)
		}
	}
	// A timer armed for the new deadline fires correctly.
	if !s.Expire(Expiry{Armed: 190, Time: 190}) {
		t.Fatal("new timer did not fire")
	}
}

// Lean: revoke_idempotent — duplicate revocation is a no-op.
func TestRevokeIdempotent(t *testing.T) {
	s := active(100, 5, 0)
	if !s.Revoke(1 << 32) {
		t.Fatal("first revoke did not change state")
	}
	epoch := s.Epoch
	if s.Revoke(1 << 32) {
		t.Fatal("second revoke reported a change")
	}
	if s.Epoch != epoch || s.Phase != Revoked {
		t.Fatalf("second revoke mutated state: %+v", s)
	}
}

// Lean: revoked_never_revived / terminal_stays_terminal — no late renewal can
// revive a revoked lease, even with the correct fence and a valid epoch.
func TestRevokedNotRevived(t *testing.T) {
	s := active(100, 0, 0)
	s.Revoke(1 << 32)
	revoked := s

	// A late renewal carrying every value the tenant could have cached.
	if revoked.Renew(1<<32, RenewReq{ID: 1, Epoch: 0, Fence: 100, Now: 10, Duration: 100}) {
		t.Fatal("late renewal revived a revoked lease")
	}
	// A replay cannot revive it either.
	revoked.LastReq = 1
	if revoked.Renew(1<<32, RenewReq{ID: 1, Epoch: 0, Fence: 100, Now: 10, Duration: 100}) {
		t.Fatal("replay revived a revoked lease")
	}
	if revoked.Phase != Revoked {
		t.Fatalf("phase = %v, want revoked", revoked.Phase)
	}
}

// Lean: expired_never_revived — an expired lease stays expired.
func TestExpiredNotRevived(t *testing.T) {
	s := active(100, 0, 0)
	if !s.Tick(100) {
		t.Fatal("tick did not expire")
	}
	expired := s
	if expired.Renew(1<<32, RenewReq{ID: 1, Epoch: 0, Fence: 100, Now: 50, Duration: 100}) {
		t.Fatal("renewal revived an expired lease")
	}
	if expired.Revoke(1 << 32) {
		t.Fatal("revoke changed an expired lease")
	}
	if expired.Phase != Expired {
		t.Fatalf("phase = %v, want expired", expired.Phase)
	}
}

// Lean: expire_inert_of_armed_lt — a timer armed below the current deadline is
// inert even if it is also overdue.
func TestExpireInertWhenArmedBelowDeadline(t *testing.T) {
	s := active(200, 0, 0)
	if s.Expire(Expiry{Armed: 100, Time: 1000}) {
		t.Fatal("timer armed below the deadline fired")
	}
	if s.Phase != Active {
		t.Fatal("lease left active state")
	}
}

// Lean: expire requires the timer to be armed at the current deadline exactly.
func TestExpireArmedAboveDeadlineInert(t *testing.T) {
	s := active(100, 0, 0)
	if s.Expire(Expiry{Armed: 150, Time: 1000}) {
		t.Fatal("timer armed above the deadline fired")
	}
}

func TestNextEpoch(t *testing.T) {
	const period = 4
	if got := NextEpoch(period, 0); got != 1 {
		t.Fatalf("NextEpoch(4,0) = %d", got)
	}
	if got := NextEpoch(period, 2); got != 3 {
		t.Fatalf("NextEpoch(4,2) = %d", got)
	}
	if got := NextEpoch(period, 3); got != 0 {
		t.Fatalf("NextEpoch(4,3) = %d, want wrap to 0", got)
	}
	// period 1 is degenerate but must still be well defined.
	if got := NextEpoch(1, 0); got != 0 {
		t.Fatalf("NextEpoch(1,0) = %d", got)
	}
}
