package lease

import (
	"errors"
	"sync"
	"sync/atomic"
	"testing"
)

// TestConcurrentMixedWorkloadStress exercises create/renew/revoke/get/sweep
// concurrently and checks the invariants that must hold without a global lock:
// no panic, no lost handle, no deadline regression, and no active lease after
// its own successful revoke.
//
// It is not a substitute for -race (this environment has no C toolchain, so the
// race detector cannot be built), but it is a strong smoke test for the shard
// locking discipline and the free-list/recycle path.
func TestConcurrentMixedWorkloadStress(t *testing.T) {
	cfg := DefaultConfig()
	cfg.Capacity = 4096
	cfg.Shards = 16
	cfg.RetentionMs = 50
	var now int64 = 1_000_000
	clock := NewManualClock(func() int64 { return atomic.LoadInt64(&now) })
	r, err := NewRegistry(cfg, clock)
	if err != nil {
		t.Fatal(err)
	}

	const workers = 32
	const iterations = 2000
	var wg sync.WaitGroup
	var ops atomic.Int64
	errCh := make(chan error, workers)

	for w := 0; w < workers; w++ {
		wg.Add(1)
		go func(w int) {
			defer wg.Done()
			for i := 0; i < iterations; i++ {
				id, err := r.Create(10_000)
				if err != nil {
					if errors.Is(err, ErrFull) {
						continue
					}
					errCh <- err
					return
				}
				ops.Add(1)

				lastDeadline := uint64(0)
				revoked := false
				for step := 0; step < 5; step++ {
					v, err := r.Get(id)
					if errors.Is(err, ErrNotFound) {
						break // swept and recycled under us; acceptable
					}
					if err != nil {
						errCh <- err
						return
					}
					if v.Deadline < lastDeadline {
						errCh <- errors.New("deadline regressed")
						return
					}
					lastDeadline = v.Deadline
					if v.Phase != Active {
						break
					}
					switch (w + i + step) % 4 {
					case 0:
						r.Revoke(id)
						if v2, err := r.Get(id); err == nil && v2.Phase == Active {
							errCh <- errors.New("lease active after revoke")
							return
						}
						revoked = true
					case 1:
						r.Renew(id, RenewReq{
							ID:       uint64(w*1000 + i + 1),
							Epoch:    v.Epoch,
							Fence:    v.Deadline,
							Duration: uint64(10_000 + step*10_000),
						})
					case 2:
						// stale request must never move the deadline backwards
						r.Renew(id, RenewReq{ID: uint64(i + 1), Epoch: v.Epoch, Fence: v.Deadline - 1, Duration: 50_000})
					case 3:
						// duplicate revoke is harmless
						r.Revoke(id)
						r.Revoke(id)
					}
					ops.Add(1)
				}
				if !revoked {
					r.Revoke(id)
				}
			}
		}(w)
	}

	// Advance the clock while workers run so lazy expiry and sweep engage.
	stop := make(chan struct{})
	var swg sync.WaitGroup
	swg.Add(1)
	go func() {
		defer swg.Done()
		for {
			select {
			case <-stop:
				return
			default:
				atomic.AddInt64(&now, 500)
				r.Sweep()
			}
		}
	}()

	wg.Wait()
	close(stop)
	swg.Wait()
	close(errCh)
	for err := range errCh {
		t.Fatalf("stress: %v", err)
	}
	if got := ops.Load(); got < workers*iterations/2 {
		t.Fatalf("only %d operations completed", got)
	}
	t.Logf("completed %d operations across %d workers", ops.Load(), workers)
}
