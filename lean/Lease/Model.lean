/-
  Lease renewal / revocation / expiry as a discrete-clock state machine.

  Time is discrete (`Nat`, the server's monotone tick counter).  Every lease
  transition happens at an integer instant chosen by the server clock, never by
  the tenant.  A renewal request echoes two fencing tokens from the snapshot the
  tenant observed:

    * `epoch` — generation counter.  It lives in `Fin period` and wraps around
                after `period` renewals.
    * `fence` — the absolute deadline of the observed snapshot.  Deadlines
                *strictly increase* on every accepted renewal, so `fence` is a
                monotone, non-wrapping fencing token.

  Both tokens must match the current lease for a non-replay renewal to be
  accepted.  The epoch alone is not sufficient precisely because it wraps; the
  `fence` token is what makes a stale request stale forever.  A replay
  (same `lastReq` id) is idempotent: it returns the current state unchanged.

  The module deliberately makes no monotonicity assumption about the instants
  carried by requests or timer deliveries.  Proofs therefore remain valid for
  arbitrary clock rollback; rollback can only make an operation fail, never
  shorten a deadline or revive a terminal lease.
-/
namespace Lease

/-- Lifecycle phase of a lease.  `revoked` and `expired` are terminal. -/
inductive Phase where
  | active
  | revoked
  | expired
  deriving DecidableEq, Repr

/-- Server-side lease record.

`deadline` is an absolute instant on the server's monotone clock and doubles as
the monotone fencing token.  `lastReq` is the request id of the most recent
accepted renewal and makes renewal retries idempotent (`0` means none). -/
structure Lease where
  epoch : Nat
  deadline : Nat
  phase : Phase
  lastReq : Nat
  deriving DecidableEq, Repr

/-- A renewal request.  It carries no tenant clock reading: `now` is stamped by
the server when the request is handled.  `epoch` and `fence` identify the
snapshot the tenant is extending; `duration` is the requested extension. -/
structure Renew where
  id : Nat
  epoch : Nat
  fence : Nat
  now : Nat
  duration : Nat
  deriving DecidableEq, Repr

/-- Delivery of an expiry timer.  `armed` is the deadline the timer was armed
for and `time` the instant the server clock reports when it fires. -/
structure Expiry where
  armed : Nat
  time : Nat
  deriving DecidableEq, Repr

/-- Generation successor.  Wraps to `0` after `period - 1`. -/
def nextEpoch (period e : Nat) : Nat :=
  if e + 1 < period then e + 1 else 0

/-- A retried request (same request id as the last accepted renewal).  Replays
are only recognised while the lease is still active; a terminal lease never
reports a replay as success. -/
def isReplay (l : Lease) (r : Renew) : Prop :=
  l.phase = .active ∧ r.id = l.lastReq ∧ r.id ≠ 0

/-- A renewal is valid iff the lease is active, both fencing tokens match the
current record, the request is not a replay, the lease has not yet reached its
deadline (strict: `now < deadline`), the requested duration is positive, and the
result strictly extends the deadline. -/
def validRenew (l : Lease) (r : Renew) : Prop :=
  l.phase = .active ∧
  r.id ≠ 0 ∧
  r.epoch = l.epoch ∧
  r.fence = l.deadline ∧
  r.now < l.deadline ∧
  0 < r.duration ∧
  l.deadline < r.now + r.duration

instance (l : Lease) (r : Renew) : Decidable (isReplay l r) := by
  unfold isReplay; infer_instance

instance (l : Lease) (r : Renew) : Decidable (validRenew l r) := by
  unfold validRenew; infer_instance

/-- The record produced by an accepted renewal. -/
def renewed (period : Nat) (l : Lease) (r : Renew) : Lease :=
  { epoch := nextEpoch period l.epoch
    deadline := r.now + r.duration
    phase := .active
    lastReq := r.id }

/-- Renewal transition.  Replays succeed without mutating state; invalid
requests return `none`. -/
def renew? (period : Nat) (l : Lease) (r : Renew) : Option Lease :=
  if isReplay l r then
    some l
  else if validRenew l r then
    some (renewed period l r)
  else
    none

/-- Revocation.  Active leases advance their epoch (invalidating in-flight
requests) and become `revoked`; any other phase is returned unchanged, which
makes revocation idempotent. -/
def revoke (period : Nat) (l : Lease) : Lease :=
  if l.phase = .active then
    { l with epoch := nextEpoch period l.epoch, phase := .revoked }
  else
    l

/-- Expiry timer.  Fires only for an active lease, only at or after the current
deadline, and only if the timer was armed for the *current* deadline.  A timer
armed for a superseded deadline is a no-op, whatever instant it fires at. -/
def expire (l : Lease) (e : Expiry) : Lease :=
  if l.phase = .active ∧ e.armed = l.deadline ∧ l.deadline ≤ e.time then
    { l with phase := .expired }
  else
    l

/-- Externally delivered events.  Order in a trace is the order in which the
server serialises them. -/
inductive Event where
  | renew (r : Renew)
  | revoke
  | expire (e : Expiry)
  deriving DecidableEq, Repr

/-- One transition from `l` under `e`. -/
def step (period : Nat) (l : Lease) : Event → Lease
  | .renew r => (renew? period l r).getD l
  | .revoke => revoke period l
  | .expire e => expire l e

/-- A trace of events. -/
def run (period : Nat) (l : Lease) : List Event → Lease
  | [] => l
  | e :: es => run period (step period l e) es

/-- A discrete clock tick to instant `t`: an active lease whose current deadline
has been reached by `t` expires.  This is the expiry event armed for the current
deadline, so the tick composes with renewals exactly as `expire` does. -/
def tick (l : Lease) (t : Nat) : Lease :=
  expire l { armed := l.deadline, time := t }

end Lease
