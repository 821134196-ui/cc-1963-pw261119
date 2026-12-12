package server

import (
	"testing"
	"time"
)

func TestHistogramPercentiles(t *testing.T) {
	var h histogram
	for i := 1; i <= 1000; i++ {
		h.observe(time.Duration(i) * time.Microsecond)
	}
	p50, p95, p99, mx, total := h.percentiles()
	if total != 1000 {
		t.Fatalf("total = %d, want 1000", total)
	}
	// Reported percentiles are bucket lower edges, so they may under-report by
	// up to one bucket width (~12% at these magnitudes), never over-report.
	near := func(got, want time.Duration) bool {
		return got <= want && got >= want*88/100
	}
	if !near(p50, 500*time.Microsecond) {
		t.Fatalf("p50 = %v, want ~500µs", p50)
	}
	if !near(p95, 950*time.Microsecond) {
		t.Fatalf("p95 = %v, want ~950µs", p95)
	}
	if !near(p99, 990*time.Microsecond) {
		t.Fatalf("p99 = %v, want ~990µs", p99)
	}
	if mx != time.Millisecond {
		t.Fatalf("max = %v", mx)
	}
}

func TestHistogramEmptyReportsZero(t *testing.T) {
	var h histogram
	p50, p95, p99, mx, total := h.percentiles()
	if total != 0 || p50 != 0 || p95 != 0 || p99 != 0 || mx != 0 {
		t.Fatalf("empty histogram reported %v %v %v %v %v", p50, p95, p99, mx, total)
	}
}

func TestBucketEdgesMonotoneAndExact(t *testing.T) {
	for _, n := range []uint64{1, 2, 7, 8, 9, 15, 16, 17, 100, 999, 1000, 1 << 20, 1 << 40} {
		b := bucketOf(n)
		lo := bucketLowerNs(b)
		if lo > n {
			t.Fatalf("bucketOf(%d)=%d has lower edge %d > sample", n, b, lo)
		}
		// The next bucket's edge must be above n, i.e. buckets partition.
		if b+1 < histBuckets && bucketLowerNs(b+1) <= n {
			t.Fatalf("bucketOf(%d)=%d but next edge %d <= sample", n, b, bucketLowerNs(b+1))
		}
	}
	for i := 1; i < histBuckets; i++ {
		if bucketLowerNs(i) < bucketLowerNs(i-1) {
			t.Fatalf("bucket edge %d below previous", i)
		}
	}
}
