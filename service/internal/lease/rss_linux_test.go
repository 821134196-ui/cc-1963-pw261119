//go:build linux

package lease

import (
	"os"
	"strconv"
	"strings"
	"testing"
)

// readRSS returns the process's resident set size in bytes, read from
// /proc/self/statm (pages are 4 KiB on the supported platforms).  Using RSS
// rather than the Go heap makes the footprint test measure what an operator
// measures with `ps`, which is the number the 196 MiB budget refers to.
func readRSS(t *testing.T) uint64 {
	t.Helper()
	b, err := os.ReadFile("/proc/self/statm")
	if err != nil {
		t.Skipf("cannot read /proc/self/statm: %v", err)
	}
	fields := strings.Fields(string(b))
	if len(fields) < 2 {
		t.Fatalf("unexpected statm format: %q", b)
	}
	pages, err := strconv.ParseUint(fields[1], 10, 64)
	if err != nil {
		t.Fatalf("parse statm: %v", err)
	}
	return pages * uint64(os.Getpagesize())
}
