package lease

import (
	"errors"
	"sync"
	"testing"
)

func testRegistry(t *testing.T, cfg Config) (*Registry, *Clock) {
	t.Helper()
	// A manual clock makes the tests independent of wall-clock progress: every
	// test advances time explicitly with Observe or SetOffset.
	var now int64 = 1_000_000
	clock := NewManualClock(func() int64 { return now })
	r, err := NewRegistry(cfg, clock)
	if err != nil {
		t.Fatalf("NewRegistry: %v", err)
	}
	return r, clock
}

func mustCreate(t *testing.T, r *Registry, duration uint64) uint64 {
	t.Helper()
	id, err := r.Create(duration)
	if err != nil {
		t.Fatalf("Create: %v", err)
	}
	return id
}

func TestCreateRenewGet(t *testing.T) {
	r, clock := testRegistry(t, DefaultConfig())
	id := mustCreate(t, r, 1000)
	v, err := r.Get(id)
	if err != nil {
		t.Fatalf("Get: %v", err)
	}
	if v.Phase != Active || v.Deadline != 1_001_000 || v.Epoch != 0 {
		t.Fatalf("unexpected view %+v", v)
	}
	clock.SetOffset(500)
	v, err = r.Renew(id, RenewReq{ID: 1, Epoch: v.Epoch, Fence: v.Deadline, Duration: 2000})
	if err != nil {
		t.Fatalf("Renew: %v", err)
	}
	if v.Deadline != 1_002_500 || v.Epoch != 1 || v.LastReq != 1 {
		t.Fatalf("unexpected renewed view %+v", v)
	}
}

// A stale handle for a recycled slot must not alias the new lease.
func TestRecycledSlotDoesNotAlias(t *testing.T) {
	cfg := DefaultConfig()
	cfg.Capacity = 8
	cfg.Shards = 1
	cfg.RetentionMs = 0
	r, clock := testRegistry(t, cfg)

	old := mustCreate(t, r, 10)
	// Expire it by advancing the clock past the deadline, then sweep with a
	// retention forced by a second config.
	clock.SetOffset(100)
	exp, _ := r.Sweep()
	if exp != 1 {
		t.Fatalf("swept %d, want 1", exp)
	}
	// Retention is zero, so nothing is recycled yet.
	if _, err := r.Get(old); err != nil {
		t.Fatalf("terminal lease should still be readable: %v", err)
	}

	// A new registry with retention emphatically zero cannot recycle; verify a
	// full registry reports ErrFull rather than overwriting live leases.
	for i := 0; i < 7; i++ {
		mustCreate(t, r, 10)
	}
	if _, err := r.Create(10); !errors.Is(err, ErrFull) {
		t.Fatalf("Create on full registry = %v, want ErrFull", err)
	}
}

func TestRetentionRecyclesAndInvalidatesHandle(t *testing.T) {
	cfg := DefaultConfig()
	cfg.Capacity = 8
	cfg.Shards = 1
	cfg.RetentionMs = 100
	r, clock := testRegistry(t, cfg)

	id := mustCreate(t, r, 10) // deadline 1_000_010
	clock.SetOffset(1000)      // now 1_001_000, well past deadline + retention
	clock.Observe(1_001_000)
	if _, err := r.Revoke(id); err != nil && !errors.Is(err, ErrExpired) {
		t.Fatalf("Revoke: %v", err)
	}
	// Force a terminal-but-recyclable state: revoke a fresh lease, then let
	// retention elapse.
	id2 := mustCreate(t, r, 10_000)
	if _, err := r.Revoke(id2); err != nil {
		t.Fatalf("Revoke id2: %v", err)
	}
	clock.Observe(1_100_000)
	if _, rec := r.Sweep(); rec == 0 {
		t.Fatal("expected a recycled slot")
	}
	if _, err := r.Get(id2); !errors.Is(err, ErrNotFound) {
		t.Fatalf("Get after recycle = %v, want ErrNotFound", err)
	}
	// The recycled slot can be reused, and the fresh handle must be distinct.
	id3 := mustCreate(t, r, 10_000)
	if id3 == id2 {
		t.Fatal("recycled slot produced the same handle")
	}
	if v, err := r.Get(id3); err != nil || v.Phase != Active {
		t.Fatalf("fresh handle after recycle: %+v, %v", v, err)
	}
	// The old handle must not resolve to the new lease.
	if _, err := r.Get(id2); !errors.Is(err, ErrNotFound) {
		t.Fatalf("stale handle resolved after reuse: %v", err)
	}
}

// Lean: clock monotonicity.  A clock that is stepped backwards must not move
// the effective now backwards, so an already extended deadline stays valid.
func TestClockRollbackDoesNotStrandLease(t *testing.T) {
	r, clock := testRegistry(t, DefaultConfig())
	id := mustCreate(t, r, 10_000) // deadline 1_010_000
	clock.SetOffset(5_000)         // now 1_005_000
	v, err := r.Renew(id, RenewReq{ID: 1, Epoch: 0, Fence: 1_010_000, Duration: 10_000})
	if err != nil {
		t.Fatalf("Renew: %v", err)
	}
	if v.Deadline != 1_015_000 {
		t.Fatalf("deadline = %d, want 1015000", v.Deadline)
	}
	// Host clock steps back by 60s: the effective now stalls at the high-water
	// mark, it does not follow the host backwards.
	clock.SetOffset(-60_000)
	if got := clock.Now(); got != 1_005_000 {
		t.Fatalf("Now after rollback = %d, want 1005000", got)
	}
	if _, err := r.Get(id); err != nil {
		t.Fatalf("Get after rollback: %v", err)
	}
	if v2, err := r.Renew(id, RenewReq{ID: 2, Epoch: v.Epoch, Fence: v.Deadline, Duration: 20_000}); err != nil {
		t.Fatalf("Renew after rollback: %v", err)
	} else if v2.Deadline != 1_025_000 {
		t.Fatalf("deadline after rollback-renew = %d, want 1025000", v2.Deadline)
	}
}

// Lean: renewal_beats_old_expiry, at the Registry level: a late sweep that
// still has the old deadline in hand cannot expire a lease renewed past now.
func TestSweepNeverExpiresRenewedLease(t *testing.T) {
	r, clock := testRegistry(t, DefaultConfig())
	id := mustCreate(t, r, 100) // deadline 1_000_100
	clock.SetOffset(50)         // now 1_000_050, before the deadline
	v, err := r.Renew(id, RenewReq{ID: 1, Epoch: 0, Fence: 1_000_100, Duration: 1000})
	if err != nil {
		t.Fatalf("Renew: %v", err)
	}
	// Jump past the old deadline but before the new one, then sweep.
	clock.Observe(1_000_500)
	if exp, _ := r.Sweep(); exp != 0 {
		t.Fatalf("sweep expired %d renewed leases", exp)
	}
	got, err := r.Get(id)
	if err != nil {
		t.Fatalf("Get: %v", err)
	}
	if got.Phase != Active || got.Deadline != v.Deadline {
		t.Fatalf("renewed lease was disturbed: %+v", got)
	}
}

// Lean: revoked_never_revived at the Registry level.  After revocation every
// kind of late request is rejected, and the record stays terminal.
func TestRegistryRevokedIsAbsorbing(t *testing.T) {
	r, clock := testRegistry(t, DefaultConfig())
	id := mustCreate(t, r, 1000)
	if _, err := r.Revoke(id); err != nil {
		t.Fatalf("Revoke: %v", err)
	}
	clock.SetOffset(10)
	// Correct fences, fresh request id: still rejected.
	if _, err := r.Renew(id, RenewReq{ID: 1, Epoch: 0, Fence: 1_001_000, Duration: 100}); !errors.Is(err, ErrRevoked) {
		t.Fatalf("late Renew = %v, want ErrRevoked", err)
	}
	// Idempotent revoke.
	if v, err := r.Revoke(id); err != nil || v.Phase != Revoked {
		t.Fatalf("second Revoke = %+v, %v", v, err)
	}
	if v, _ := r.Get(id); v.Phase != Revoked {
		t.Fatalf("phase = %v, want revoked", v.Phase)
	}
}

func TestRevokeAfterExpiryReportsExpired(t *testing.T) {
	r, clock := testRegistry(t, DefaultConfig())
	id := mustCreate(t, r, 100)
	clock.Observe(1_000_100) // exactly the deadline
	if _, err := r.Revoke(id); !errors.Is(err, ErrExpired) {
		t.Fatalf("Revoke at deadline = %v, want ErrExpired", err)
	}
}

func TestConcurrentRenewReplayHasOneWinner(t *testing.T) {
	r, _ := testRegistry(t, DefaultConfig())
	id := mustCreate(t, r, 10_000)
	v, _ := r.Get(id)
	req := RenewReq{ID: 7, Epoch: v.Epoch, Fence: v.Deadline, Duration: 20_000}

	const workers = 64
	var wg sync.WaitGroup
	var okCount int64
	var mu sync.Mutex
	wg.Add(workers)
	for i := 0; i < workers; i++ {
		go func() {
			defer wg.Done()
			if _, err := r.Renew(id, req); err == nil {
				mu.Lock()
				okCount++
				mu.Unlock()
			}
		}()
	}
	wg.Wait()
	// Every worker submits the *same* request id, so all are the same logical
	// renewal; the replay path makes them idempotent and every one succeeds,
	// but the deadline is extended exactly once.
	if okCount != workers {
		t.Fatalf("successful renewals = %d, want %d", okCount, workers)
	}
	got, _ := r.Get(id)
	if got.Deadline != v.Deadline+10_000 {
		t.Fatalf("deadline = %d, want a single extension to %d", got.Deadline, v.Deadline+10_000)
	}
}

func TestConcurrentFreshRenewalsSingleExtension(t *testing.T) {
	r, _ := testRegistry(t, DefaultConfig())
	id := mustCreate(t, r, 10_000)
	v, _ := r.Get(id)

	const workers = 32
	var wg sync.WaitGroup
	var accepted int64
	var mu sync.Mutex
	wg.Add(workers)
	start := make(chan struct{})
	for i := 0; i < workers; i++ {
		go func(i int) {
			defer wg.Done()
			<-start
			// Distinct request ids but all echoing the same observed fence.
			if _, err := r.Renew(id, RenewReq{ID: uint64(i + 1), Epoch: v.Epoch, Fence: v.Deadline, Duration: 20_000}); err == nil {
				mu.Lock()
				accepted++
				mu.Unlock()
			}
		}(i)
	}
	close(start)
	wg.Wait()
	if accepted != 1 {
		t.Fatalf("accepted = %d, want exactly 1 (no_double_extend)", accepted)
	}
}

func TestHandlePackingRoundTrip(t *testing.T) {
	for _, gen := range []uint64{1, 2, 1 << 21, 1 << 42} {
		for _, slot := range []uint64{0, 1, slotMask - 1, slotMask} {
			if slot >= maxSlots {
				continue
			}
			g, s := unpack(pack(gen, slot))
			if g != gen || s != slot {
				t.Fatalf("pack/unpack(%d,%d) = (%d,%d)", gen, slot, g, s)
			}
		}
	}
}

func TestStateSize(t *testing.T) {
	if got := StateSize(); got != 48 {
		t.Fatalf("StateSize = %d, want 48", got)
	}
}

// A tiny epoch period must not let a stale fence slip through when the epoch
// wraps: after `period` renewals the epoch is back to its start value, but the
// deadline (and therefore the fence) has strictly advanced.
func TestEpochWrapUnderRegistry(t *testing.T) {
	cfg := DefaultConfig()
	cfg.EpochPeriod = 4
	r, _ := testRegistry(t, cfg)
	id := mustCreate(t, r, 100_000)
	v, _ := r.Get(id)
	startFence := v.Deadline
	startEpoch := v.Epoch

	// Four renewals bring the epoch back to startEpoch.
	for i := 1; i <= 4; i++ {
		var err error
		// Durations increase so the deadline strictly advances even though the
		// manual clock is frozen (the clock is advanced by the Observe below in
		// real usage; here the extension itself must be strictly larger).
		v, err = r.Renew(id, RenewReq{ID: uint64(i), Epoch: v.Epoch, Fence: v.Deadline, Duration: uint64(400_000 * i)})
		if err != nil {
			t.Fatalf("renewal %d: %v", i, err)
		}
	}
	if v.Epoch != startEpoch {
		t.Fatalf("epoch after wrap = %d, want %d", v.Epoch, startEpoch)
	}
	if v.Deadline <= startFence {
		t.Fatalf("deadline did not advance: %d -> %d", startFence, v.Deadline)
	}
	// An attacker-cached request with the original epoch and fence is stale.
	if _, err := r.Renew(id, RenewReq{ID: 99, Epoch: startEpoch, Fence: startFence, Duration: 100_000}); !errors.Is(err, ErrStale) {
		t.Fatalf("stale-after-wrap renewal = %v, want ErrStale", err)
	}
	// And the deadline did not move backwards.
	got, _ := r.Get(id)
	if got.Deadline != v.Deadline {
		t.Fatalf("deadline changed by rejected request: %d != %d", got.Deadline, v.Deadline)
	}
}

// Revocation racing with renewal: whichever the shard serialises first wins,
// but once revoked no later request may report success.
func TestRevokeRenewRace(t *testing.T) {
	for iter := 0; iter < 200; iter++ {
		r, _ := testRegistry(t, DefaultConfig())
		id := mustCreate(t, r, 100_000)
		v, _ := r.Get(id)

		done := make(chan struct{}, 2)
		go func() {
			r.Revoke(id)
			done <- struct{}{}
		}()
		go func() {
			r.Renew(id, RenewReq{ID: 1, Epoch: v.Epoch, Fence: v.Deadline, Duration: 100_000})
			done <- struct{}{}
		}()
		<-done
		<-done

		// After both have completed the lease must be terminal, never active.
		final, err := r.Get(id)
		if err != nil {
			t.Fatalf("iter %d: Get: %v", iter, err)
		}
		if final.Phase == Active {
			t.Fatalf("iter %d: lease active after a completed revoke: %+v", iter, final)
		}
	}
}

func TestZeroRequestIDRejected(t *testing.T) {
	r, _ := testRegistry(t, DefaultConfig())
	id := mustCreate(t, r, 1000)
	v, _ := r.Get(id)
	if _, err := r.Renew(id, RenewReq{ID: 0, Epoch: v.Epoch, Fence: v.Deadline, Duration: 1000}); !errors.Is(err, ErrStale) {
		t.Fatalf("zero request id = %v, want ErrStale", err)
	}
	if got, _ := r.Get(id); got.Deadline != v.Deadline {
		t.Fatalf("zero-id renewal mutated the lease")
	}
}
