package server

import (
	"sync/atomic"
	"time"
)

// histogram is a lock-free log-bucketed latency histogram.  The lease path is
// allocation-free; a mutex or a slice-per-request here would reintroduce both
// contention and GC pressure on the very path being measured.
//
// For a nanosecond value n >= 8 let k = bits.Len64(n) (so 2^(k-1) <= n < 2^k)
// and s = k-4.  Bucket 8+(k-4)*8+m, m in [0,8), holds n with
// (8+m)<<s <= n < (9+m)<<s.  Buckets 0..7 hold n < 8 directly, so the whole
// index space is dense and monotone.  A uint64 nanosecond value has k <= 64, so
// indices reach at most 8+60*8+7 = 495.  Resolution is ~12%.
const histBuckets = 16 + 60*8

type histogram struct {
	counts [histBuckets]atomic.Uint64
	total  atomic.Uint64
	max    atomic.Uint64
}

func bucketOf(ns uint64) int {
	if ns < 16 {
		return int(ns)
	}
	k := 0
	for v := ns; v > 0; v >>= 1 {
		k++
	}
	s := uint(k - 4)
	m := int(ns>>s) - 8 // 0..7; ns >> (k-1) is 1, so this lands in range
	idx := 16 + (k-5)*8 + m
	if idx >= histBuckets {
		idx = histBuckets - 1
	}
	return idx
}

// bucketLowerNs is the inclusive lower edge of bucket i.  Percentiles report
// this edge so the reported value is never above the true sample (an estimate
// that errs low is the conservative direction for an SLO check).
func bucketLowerNs(i int) uint64 {
	if i < 16 {
		return uint64(i)
	}
	j := i - 16
	k := uint(j/8 + 5)
	m := uint64(j % 8)
	return (8 + m) << (k - 4)
}

func (h *histogram) observe(d time.Duration) {
	ns := uint64(d)
	if ns == 0 {
		ns = 1
	}
	h.counts[bucketOf(ns)].Add(1)
	h.total.Add(1)
	for {
		cur := h.max.Load()
		if ns <= cur || h.max.CompareAndSwap(cur, ns) {
			break
		}
	}
}

// percentiles returns p50, p95, p99 and the exact max, plus the sample count.
// With no samples everything is zero so a dashboard cannot claim an SLO from a
// handful of requests.
func (h *histogram) percentiles() (p50, p95, p99, max time.Duration, total uint64) {
	total = h.total.Load()
	if total == 0 {
		return 0, 0, 0, 0, 0
	}
	targets := [3]uint64{
		total * 50 / 100,
		total * 95 / 100,
		total * 99 / 100,
	}
	var out [3]time.Duration
	var cum uint64
	ti := 0
	for i := 0; i < histBuckets && ti < 3; i++ {
		c := h.counts[i].Load()
		if c == 0 {
			continue
		}
		cum += c
		for ti < 3 && cum > targets[ti] {
			out[ti] = time.Duration(bucketLowerNs(i))
			ti++
		}
	}
	return out[0], out[1], out[2], time.Duration(h.max.Load()), total
}
