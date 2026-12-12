package lease

import (
	"sync/atomic"
	"time"
)

// Clock is the server's monotone millisecond clock.
//
// It reads a base instant plus the process's monotone elapsed time (time.Since
// uses the monotonic clock reading, so an NTP step cannot move it) and then
// clamps to the highest value ever observed.  Therefore the effective `now` is
// monotone even if the host clock is stepped backwards: the rollback can only
// stall the clock at its high-water mark, never move it backwards.  This is the
// property the Lean model assumes of `Renew.now` and `Expiry.time`.
type Clock struct {
	source func() int64 // raw milliseconds, before clamping
	offset atomic.Int64 // synthetic skew applied to the source reading
	last   atomic.Uint64
}

// NewClock returns a clock anchored at wall time `baseMs` and advancing with
// the process's monotone clock.  Callers pass time.Now().UnixMilli().
func NewClock(baseMs int64) *Clock {
	start := time.Now()
	return &Clock{source: func() int64 {
		return baseMs + time.Since(start).Milliseconds()
	}}
}

// NewManualClock returns a Clock whose raw reading is supplied by source.  It
// exists so tests and benchmarks can freeze or step time deterministically; the
// clamping-to-high-water-mark behaviour is identical to NewClock.
func NewManualClock(source func() int64) *Clock {
	return &Clock{source: source}
}

// SetOffset changes the synthetic skew added before clamping.  Negative values
// simulate a clock step backwards.
func (c *Clock) SetOffset(ms int64) { c.offset.Store(ms) }

// Raw reports the unclamped reading.  Exposed for tests that assert a rollback
// really was attempted.
func (c *Clock) Raw() uint64 {
	v := c.source() + c.offset.Load()
	if v < 0 {
		return 0
	}
	return uint64(v)
}

// Now returns max(previous Now, raw).  Monotone by construction.
func (c *Clock) Now() uint64 {
	raw := c.Raw()
	for {
		last := c.last.Load()
		if raw <= last {
			return last
		}
		if c.last.CompareAndSwap(last, raw) {
			return raw
		}
	}
}

// Observe clamps the clock forward to `t` and returns the effective instant.
// Server code stamps `Now` itself, so this is only used when importing an
// externally observed instant (e.g. a timer delivery or a test).
func (c *Clock) Observe(t uint64) uint64 {
	for {
		last := c.last.Load()
		if t <= last {
			return last
		}
		if c.last.CompareAndSwap(last, t) {
			return t
		}
	}
}
