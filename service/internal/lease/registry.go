package lease

import (
	"errors"
	"sync"
	"sync/atomic"
	"time"
	"unsafe"
)

// Handle packing.
//
// A handle is `gen<<slotBits | slot`.  The slot is a dense index into a
// preallocated arena; the generation makes handles unguessable after reuse and
// lets a lookup detect a stale handle in O(1) with no hash index.  This is why
// one million leases cost tens of MB rather than a ~100-byte-per-entry Go map.
const (
	slotBits = 21
	slotMask = 1<<slotBits - 1
	maxSlots = 1 << slotBits
)

// Terminal outcomes.  ErrRevoked and ErrExpired are terminal; ErrStale means a
// fence or epoch mismatch, i.e. a late duplicate or a pre-revocation request.
var (
	ErrNotFound = errors.New("lease: not found")
	ErrStale    = errors.New("lease: stale fence or epoch")
	ErrRevoked  = errors.New("lease: revoked")
	ErrExpired  = errors.New("lease: expired")
	ErrFull     = errors.New("lease: registry full")
)

// Config controls a Registry.
type Config struct {
	// Capacity is the number of lease slots; at most 2^21, a multiple of Shards.
	Capacity uint64
	// Shards is the number of independently locked shards; a divisor of
	// Capacity.  256 shards is enough to keep lock contention off the p95 path
	// at the target request rate.
	Shards uint64
	// EpochPeriod is the wrap period of the generation counter.  Renewal
	// advances the epoch modulo EpochPeriod.  Production uses 1<<32; tests use
	// tiny values to exercise the wrap.
	EpochPeriod uint64
	// RetentionMs is how long a terminal lease stays queryable before its slot
	// is recycled.  Zero keeps terminal leases forever.
	RetentionMs uint64
}

// DefaultConfig is sized for the 1,000,000-lease / 196 MiB target with headroom.
func DefaultConfig() Config {
	return Config{
		Capacity:    1 << 20, // 1,048,576 slots, 50,331,648 bytes of State
		Shards:      256,
		EpochPeriod: 1 << 32,
		RetentionMs: 10 * 60 * 1000,
	}
}

// Registry is the lease store.  Every operation stamps `now` from the registry
// clock; no timestamp is ever taken from a request.
type Registry struct {
	cfg   Config
	clock *Clock
	slots []State // one contiguous arena, indexed by slot
	shard []shardMeta

	nextNew atomic.Uint64 // round-robin create cursor

	created  atomic.Uint64
	renewals atomic.Uint64
	expired  atomic.Uint64
	revoked  atomic.Uint64
}

type shardMeta struct {
	mu   sync.Mutex
	free []uint32 // recycled slot indices
	next uint32   // next never-used slot index within this shard's range
	base uint64   // first global slot owned by this shard
	size uint32   // slots owned by this shard
}

// NewRegistry allocates the arena once.  Steady-state operation performs no
// heap allocation for lease state.
func NewRegistry(cfg Config, clock *Clock) (*Registry, error) {
	if cfg.Shards == 0 || cfg.Capacity == 0 || cfg.Capacity > maxSlots ||
		cfg.Capacity%cfg.Shards != 0 || cfg.EpochPeriod == 0 || clock == nil {
		return nil, errors.New("lease: invalid config")
	}
	per := cfg.Capacity / cfg.Shards
	r := &Registry{
		cfg:   cfg,
		clock: clock,
		slots: make([]State, cfg.Capacity),
		shard: make([]shardMeta, cfg.Shards),
	}
	for i := range r.shard {
		r.shard[i].base = uint64(i) * per
		r.shard[i].size = uint32(per)
	}
	return r, nil
}

// Config returns the registry configuration.
func (r *Registry) Config() Config { return r.cfg }

// StateSize reports sizeof(State) so the memory budget is checkable in a test
// rather than assumed.
func StateSize() uint64 { return uint64(unsafe.Sizeof(State{})) }

// Stats is a point-in-time operational snapshot.
type Stats struct {
	Capacity uint64
	Created  uint64
	Renewals uint64
	Revoked  uint64
	Expired  uint64
}

// Stats returns counters for the availability dashboard.
func (r *Registry) Stats() Stats {
	return Stats{
		Capacity: r.cfg.Capacity,
		Created:  r.created.Load(),
		Renewals: r.renewals.Load(),
		Revoked:  r.revoked.Load(),
		Expired:  r.expired.Load(),
	}
}

func (r *Registry) shardOf(slot uint64) *shardMeta {
	return &r.shard[slot/(r.cfg.Capacity/r.cfg.Shards)]
}

func unpack(id uint64) (gen, slot uint64) { return id >> slotBits, id & slotMask }

func pack(gen, slot uint64) uint64 { return gen<<slotBits | slot }

// load returns the live record for a handle, or nil if the handle is stale.
// The caller must hold the owning shard's mutex.
func (r *Registry) load(id uint64, s *shardMeta) *State {
	gen, slot := unpack(id)
	if slot >= r.cfg.Capacity || gen == 0 ||
		slot < s.base || slot >= s.base+uint64(s.size) {
		return nil
	}
	st := &r.slots[slot]
	if st.Gen != gen || st.Phase == Free {
		return nil
	}
	return st
}

// Create allocates a lease expiring at now+duration and returns its handle.
func (r *Registry) Create(duration uint64) (uint64, error) {
	if duration == 0 {
		return 0, errors.New("lease: zero duration")
	}
	now := r.clock.Now()
	n := r.cfg.Shards
	start := r.nextNew.Add(1) - 1
	for i := uint64(0); i < n; i++ {
		si := (start + i) % n
		s := &r.shard[si]
		s.mu.Lock()
		var local uint32
		switch {
		case len(s.free) > 0:
			local = s.free[len(s.free)-1]
			s.free = s.free[:len(s.free)-1]
		case s.next < s.size:
			local = s.next
			s.next++
		default:
			s.mu.Unlock()
			continue
		}
		slot := s.base + uint64(local)
		st := &r.slots[slot]
		st.Gen++
		if st.Gen == 0 {
			st.Gen = 1 // handle 0 is never valid
		}
		gen := st.Gen
		st.Epoch = 0
		st.LastReq = 0
		st.TermAt = 0
		st.Deadline = now + duration
		st.Phase = Active
		s.mu.Unlock()
		r.created.Add(1)
		return pack(gen, slot), nil
	}
	return 0, ErrFull
}

// Renew extends the lease `id`.  A request whose Fence is the observed deadline
// and whose Epoch is the observed generation is a fresh extension; a request
// with the last request id is an idempotent replay; anything else is stale.
func (r *Registry) Renew(id uint64, req RenewReq) (View, error) {
	_, slot := unpack(id)
	if slot >= r.cfg.Capacity {
		return View{}, ErrNotFound
	}
	s := r.shardOf(slot)
	req.Now = r.clock.Now()
	s.mu.Lock()
	defer s.mu.Unlock()
	st := r.load(id, s)
	if st == nil {
		return View{}, ErrNotFound
	}
	if req.ID == 0 {
		// A zero id cannot be an idempotency key and cannot be a replay.
		return st.View(), ErrStale
	}
	// Lazy expiry is the Lean `tick` with a timer armed at the current deadline,
	// so a lease already extended past `now` is untouched.  A delayed sweep can
	// therefore never expire a lease that a renewal just extended.
	if st.Tick(req.Now) {
		st.TermAt = req.Now
		r.expired.Add(1)
	}
	replay := IsReplay(*st, req)
	if !st.Renew(r.cfg.EpochPeriod, req) {
		switch st.Phase {
		case Revoked:
			return st.View(), ErrRevoked
		case Expired:
			return st.View(), ErrExpired
		default:
			return st.View(), ErrStale
		}
	}
	if !replay {
		r.renewals.Add(1)
	}
	return st.View(), nil
}

// Revoke terminates a lease.  Revoking an already revoked lease succeeds and
// returns the unchanged terminal view (idempotent); revoking an expired lease
// reports ErrExpired.
func (r *Registry) Revoke(id uint64) (View, error) {
	_, slot := unpack(id)
	if slot >= r.cfg.Capacity {
		return View{}, ErrNotFound
	}
	s := r.shardOf(slot)
	now := r.clock.Now()
	s.mu.Lock()
	defer s.mu.Unlock()
	st := r.load(id, s)
	if st == nil {
		return View{}, ErrNotFound
	}
	if st.Tick(now) {
		st.TermAt = now
		r.expired.Add(1)
	}
	if st.Phase == Expired {
		return st.View(), ErrExpired
	}
	if st.Revoke(r.cfg.EpochPeriod) {
		st.TermAt = now
		r.revoked.Add(1)
	}
	return st.View(), nil
}

// Get returns the current view, applying lazy expiry.
func (r *Registry) Get(id uint64) (View, error) {
	_, slot := unpack(id)
	if slot >= r.cfg.Capacity {
		return View{}, ErrNotFound
	}
	s := r.shardOf(slot)
	now := r.clock.Now()
	s.mu.Lock()
	defer s.mu.Unlock()
	st := r.load(id, s)
	if st == nil {
		return View{}, ErrNotFound
	}
	if st.Tick(now) {
		st.TermAt = now
		r.expired.Add(1)
	}
	return st.View(), nil
}

// Sweep applies `tick` to every overdue active lease and, if a retention is
// configured, recycles long-terminal slots.  It returns how many leases were
// expired and how many slots were recycled.  Sweep is not required for
// correctness (every read applies lazy expiry); it bounds the work needed to
// reclaim memory and to make terminal states visible to monitoring.
func (r *Registry) Sweep() (expired, recycled int) {
	now := r.clock.Now()
	var cutoff uint64
	if r.cfg.RetentionMs > 0 {
		if now > r.cfg.RetentionMs {
			cutoff = now - r.cfg.RetentionMs
		}
	}
	for si := range r.shard {
		s := &r.shard[si]
		s.mu.Lock()
		for j := uint32(0); j < s.next; j++ {
			st := &r.slots[s.base+uint64(j)]
			switch st.Phase {
			case Active:
				if st.Tick(now) {
					st.TermAt = now
					r.expired.Add(1)
					expired++
				}
			}
			if r.cfg.RetentionMs > 0 && st.Phase != Free && st.Phase != Active &&
				st.TermAt <= cutoff {
				r.recycle(s, s.base+uint64(j))
				recycled++
			}
		}
		s.mu.Unlock()
	}
	return expired, recycled
}

// recycle clears a terminal slot and returns it to the free list.  Gen is
// retained and incremented on reuse, so every old handle for the slot stays
// NotFound.
func (r *Registry) recycle(s *shardMeta, slot uint64) {
	st := &r.slots[slot]
	st.Phase = Free
	st.LastReq = 0
	st.Deadline = 0
	st.Epoch = 0
	st.TermAt = 0
	// The free list stores the local index, not the global slot.
	local := uint32(slot - s.base)
	s.free = append(s.free, local)
}

// SweepInterval is a sensible background sweep cadence for the configured
// retention: often enough that terminal slots are reclaimed promptly, rare
// enough that the scan cost is negligible.
func (r *Registry) SweepInterval() time.Duration {
	return 100 * time.Millisecond
}
