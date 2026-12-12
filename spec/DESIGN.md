# Cloud device lease renewal: specification and proof map

This repository contains two refinements of one state machine:

* `lean/` — a Lean 4 model of lease renewal, revocation and expiry on a
  discrete clock, with machine-checked proofs of the safety properties the
  service is required to have.
* `service/` — a Go implementation of the same state machine behind an HTTP
  API, with tests that pin each proof to the Go branch that must preserve it,
  and benchmarks that verify the 196 MiB / 11 ms / 99.95% targets.

The key design decision is that **a renewing tenant echoes two fencing tokens**:
the generation counter `epoch` and the absolute deadline `fence`.  The epoch
alone is insufficient because it is allowed to wrap around; the deadline is a
monotone, non-wrapping fence.  Together they make every late request
unmistakably stale, even after a wrap.

## 1. State

| Lean (`lean/Lease/Model.lean`) | Go (`service/internal/lease/state.go`) | Meaning |
| --- | --- | --- |
| `epoch : Nat` | `State.Epoch uint64` | generation counter, lives in `[0, period)` |
| `deadline : Nat` | `State.Deadline uint64` | absolute expiry instant; also the fence token |
| `phase : Phase` | `State.Phase` | `active`, `revoked`, `expired` |
| `lastReq : Nat` | `State.LastReq uint64` | id of the last accepted renewal (idempotency key) |

`State` also carries two storage-only fields the model does not need: `Gen`
(handle generation, so a recycled slot returns `NotFound` without an index) and
`TermAt` (the instant the lease became terminal, used for retention).  The
whole record is 48 bytes, and one million slots live in a single contiguous
arena: 48 MiB.

## 2. Transitions

All instants are stamped by the **server**.  A request never carries a clock
reading; the Go API's `RenewReq.Now` is overwritten from the registry clock
before the state machine sees it.

### Renewal (`renew?` / `Registry.Renew`)

Accepted iff all of:

1. `phase = active`
2. `req.id ≠ 0`
3. `req.epoch = epoch`
4. `req.fence = deadline`
5. `now < deadline`  — strictly before expiry
6. `0 < duration`
7. `deadline < now + duration` — a strict extension

On acceptance: `epoch ← e+1 mod period`, `deadline ← now + duration`,
`lastReq ← id`.  A request whose `id` equals `lastReq` (and is non-zero) is an
idempotent **replay**: it returns the current record and does not extend again.

### Revocation (`revoke` / `Registry.Revoke`)

For an active lease: `epoch ← e+1 mod period`, `phase ← revoked`.  For any
terminal lease: unchanged (`revoke_idempotent`).  Revocation is therefore
absorbing (`revoked_never_revived`): no subsequent request, with any epoch,
fence or request id, can make the lease active again.

### Expiry (`expire` / `Registry` tick)

A timer carries the deadline it was `armed` for and the instant it fired.  It
fires iff `phase = active ∧ armed = deadline ∧ deadline ≤ time`.  A timer armed
for a superseded deadline is inert at any instant
(`renewal_beats_old_expiry`).  In the service, every read applies this
transition first with `armed = current deadline`, so a delayed sweep can never
expire a lease that a concurrent renewal just extended.

## 3. Proof map

Every theorem is in `lean/Lease/Theorems.lean` and is checked by
`lake build`; `lean/Audit.lean` prints the axioms of each headline theorem, and
all of them depend only on `propext` and `Quot.sound` — no `sorry`, no
`native_decide`.

| Requirement | Theorems | Go test |
| --- | --- | --- |
| A valid renewal precedes (and defeats) the old expiry event | `renewal_beats_old_expiry`, `renew_deadline_gt` | `TestRenewalBeatsOldExpiry`, `TestSweepNeverExpiresRenewedLease` |
| Same-instant boundary | `boundary_same_instant`, `expire_same_instant_disjoint`, `renew_at_deadline_rejected`, `expire_at_deadline_fires` | `TestBoundarySameInstant`, `TestRenewAtDeadlineReturnsConflict` |
| Clock rollback | `deadline_mono_run`, `step_deadline_mono` | `TestClockRollbackDoesNotStrandLease` |
| Duplicate revocation | `revoke_idempotent` | `TestRevokeIdempotent`, `TestRegistryRevokedIsAbsorbing` |
| A revoked lease cannot be revived by a late request | `revoked_never_revived`, `terminal_stays_terminal` | `TestRevokedNotRevived`, `TestRevokeRenewRace` |
| An expired lease cannot be revived | `expired_never_revived` | `TestExpiredNotRevived` |
| Replay cannot double-extend | `no_double_extend`, `replay_is_identity`, `accepted_extends_or_replays` | `TestNoDoubleExtendWithSameFence`, `TestConcurrentRenewReplayHasOneWinner` |
| Epoch wrap-around | `nextEpoch_iterate_period`, `epoch_wraps`, `renew_fence_closes_wrap` | `TestNextEpoch`, `TestStaleFenceRejectedAfterEpochWrap`, `TestEpochWrapUnderRegistry` |
| Stale fence rejection | `stale_fence_rejected`, `late_renew_rejected` | `TestStaleFenceRejected`, `TestRenewAtOrAfterDeadlineRejected` |

### Why the fence, not just the epoch

`nextEpoch_iterate_period` proves that after exactly `period` renewals the epoch
returns to its starting value.  If only the epoch were checked, a request cached
before those renewals would look current again.  The fence is the deadline,
which `renew_deadline_gt` proves strictly increases on every accepted renewal;
`renew_fence_closes_wrap` then shows that any request echoing the original
deadline has `fence < deadline` and is rejected by `validRenew`.  The epoch is
kept for cheap generation checks and to invalidate in-flight requests on
revocation; the fence is the security boundary.

### Clock rollback

The model makes no assumption that request or timer instants are monotone.
`deadline_mono_run` shows deadlines never decrease under an arbitrary trace,
whatever instants arrive.  The Go clock additionally clamps to its high-water
mark (`Clock.Now`), so a backwards host-clock step stalls `now` rather than
moving it backwards; the two together mean rollback can only cause a renewal to
be rejected as early, never to shorten or revive a lease.

## 4. Non-functional targets

| Metric | Target | Measured | How |
| --- | --- | --- | --- |
| Resident memory for 1,000,000 leases | ≤ 196 MiB | 114 MiB RSS end to end (VmHWM 116.6 MiB); 48 MiB of it is lease state | `go test ./internal/lease -run TestMillionLeaseFootprint -v`; `leasebench -mode=fill` + `/proc/<pid>/status` |
| Renewal p95 | < 11 ms | 7 µs server-side (p99 18 µs); 1.26 ms client-observed over 64 keep-alive connections | `/healthz` `p95_us`; `leasebench -mode=renew` |
| Availability | 99.95% | 0 server errors in 2.97 M requests; 73/965,325 renewals returned 409 (7.6e-5), none 5xx | `/healthz` `availability`; `leasebench` failure breakdown |

Notes on measurement:

* `TestMillionLeaseFootprint` reads RSS from `/proc/self/statm` after touching
  every slot, and asserts the delta is at most the arena size plus a constant.
* The HTTP latency percentiles are also exported by `/healthz` (`p50_us`,
  `p95_us`, `p99_us`) from a lock-free log-bucketed histogram.  The server-side
  number isolates handler cost from client and kernel scheduling; the
  client-side number in this sandbox shows ~80 ms p99 spikes that reproduce
  against a zero-logic echo server, i.e. they are cgroup CPU throttling (the
  container has a 2-CPU CFS quota shared by the benchmark), not lease code.
  Run the benchmark with the server and client on separate machines, or with
  the container's CPU quota removed, to observe the client-side p99.

### Reproduce

```sh
# proofs
cd lean && lake build
lake exe check            # executable smoke test
lake env lean Audit.lean  # axiom audit

# tests
cd service && go test ./...
go test ./internal/lease -run 'TestMillion|TestConcurrentMixedWorkloadStress' -v

# metrics
go build -o leasesvc ./cmd/leasesvc
go build -o leasebench ./cmd/leasebench
./leasesvc -addr 127.0.0.1:8080 &
PID=$!
./leasebench -mode=fill  -base=http://127.0.0.1:8080 -leases=1000000
grep VmHWM /proc/$PID/status
./leasebench -mode=renew -base=http://127.0.0.1:8080 -handles=handles.jsonl -pid=$PID
```

`go test -race` is not runnable in this environment (no C toolchain, so cgo and
therefore the race detector cannot be built).  The concurrency guarantees are
exercised by `TestConcurrentMixedWorkloadStress`, which drives create / renew /
revoke / get / sweep from 32 workers while advancing the clock, plus the
targeted race tests `TestRevokeRenewRace`, `TestConcurrentRenewReplayHasOneWinner`
and `TestConcurrentFreshRenewalsSingleExtension`.  Run `-race` in CI where a C
compiler is available.

## 5. Availability design

* Every endpoint returns a non-2xx status on rejection; none substitutes a
  success.  `Revoked`, `Expired` and `Stale` are all `409 Conflict`.
* `/healthz` reports liveness plus the observed error ratio and latency
  percentiles against the SLO; `/readyz` reports capacity readiness.  A
  registry at capacity returns `503` on `Create` rather than overcommitting.
* Reads apply lazy expiry and take a per-shard mutex held for a handful of
  operations; 256 shards keep the p95 path uncontended.  The sweep is
  background-only and not required for correctness.
* Terminal leases are retained for `-retention-ms` (default 10 minutes) so that
  a double revoke or a post-revocation query observes the terminal state, then
  their slots are recycled with the generation bumped so old handles stay
  `NotFound`.
