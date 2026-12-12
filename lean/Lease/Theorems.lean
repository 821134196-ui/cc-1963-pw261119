import Lease.Model

/-!
# Safety properties of the lease state machine

The proofs below are the contract that the Go service in `service/` is a
refinement of.  All of them hold for *arbitrary* instants supplied by requests
and timers; only the server's own `now` is trusted, and even it may roll back.
The safety story is therefore independent of clock synchronisation:

* `deadline_mono_run` — deadlines never decrease, so rollback can never shorten
  or lengthen an existing lease retroactively.
* `renew_deadline_gt` / `no_double_extend` — an accepted renewal strictly
  extends; a duplicate submission carrying the same fence cannot extend twice.
* `renewal_beats_old_expiry` — once a renewal is accepted, every expiry armed
  for the superseded deadline is inert forever (ordering of a valid renewal vs
  the old expiry event).
* `revoked_never_revived` / `expired_never_revived` — revoked and expired are
  absorbing: no late request, replay or timer ever revives a revoked lease.
* `revoke_idempotent` / `expire_same_instant_disjoint` — duplicate revoke and
  the same-instant boundary case.
* `nextEpoch_iterate_period` and `renew_fence_closes_wrap` — after `period`
  renewals the epoch returns to its start value while the deadline is strictly
  larger, so the fence closes the wrap-around hole.
-/

namespace Lease

/-! ## Basic renewal lemmas -/

section Renewal

variable {period : Nat}

theorem renew?_some_of_replay {l : Lease} {r : Renew} {l' : Lease}
    (h : renew? period l r = some l') (hr : isReplay l r) : l' = l := by
  unfold renew? at h
  rw [if_pos hr] at h
  injection h with hl
  exact hl.symm

theorem renew?_some_of_valid {l : Lease} {r : Renew} {l' : Lease}
    (h : renew? period l r = some l') (hr : ¬ isReplay l r) :
    validRenew l r ∧ l' = renewed period l r := by
  unfold renew? at h
  rw [if_neg hr] at h
  by_cases hv : validRenew l r
  · rw [if_pos hv] at h
    injection h with hl
    exact ⟨hv, hl.symm⟩
  · rw [if_neg hv] at h
    exact absurd h (by simp)

theorem renew?_none_of_not_active {l r} (h : l.phase ≠ .active) :
    renew? period l r = none := by
  unfold renew?
  have hr : ¬ isReplay l r := by rintro ⟨h1, -⟩; exact h h1
  rw [if_neg hr]
  have hv : ¬ validRenew l r := by rintro ⟨h1, -⟩; exact h h1
  rw [if_neg hv]

/-- A successful non-replay renewal strictly increases the deadline. -/
theorem renew_deadline_gt {l r l'} (h : renew? period l r = some l')
    (hr : ¬ isReplay l r) : l.deadline < l'.deadline := by
  obtain ⟨hv, rfl⟩ := renew?_some_of_valid h hr
  exact hv.2.2.2.2.2.2

/-- The renewal deadline is exactly the server-stamped instant plus the
requested duration; a tenant clock reading never participates. -/
theorem renew_deadline_eq {l r l'} (h : renew? period l r = some l')
    (hr : ¬ isReplay l r) : l'.deadline = r.now + r.duration := by
  obtain ⟨_, rfl⟩ := renew?_some_of_valid h hr
  rfl

theorem renew_epoch_eq_next {l r l'} (h : renew? period l r = some l')
    (hr : ¬ isReplay l r) : l'.epoch = nextEpoch period l.epoch := by
  obtain ⟨_, rfl⟩ := renew?_some_of_valid h hr
  rfl

/-- A successful renewal leaves the lease active. -/
theorem renew_phase {l r l'} (h : renew? period l r = some l') :
    l'.phase = .active := by
  by_cases hr : isReplay l r
  · have hl : l' = l := renew?_some_of_replay h hr
    rw [hl]
    exact hr.1
  · obtain ⟨_, hl⟩ := renew?_some_of_valid h hr
    rw [hl]
    rfl

/-- The fence token of a valid renewal equals the current deadline. -/
theorem valid_fence_eq {l r} (h : validRenew l r) : r.fence = l.deadline :=
  h.2.2.2.1

/-- A request built against an older snapshot (its fence is below the current
deadline) is rejected.  This is what makes stale requests harmless even after
the epoch has wrapped. -/
theorem stale_fence_rejected {l r} (h : r.fence < l.deadline) : ¬ validRenew l r := by
  intro hv
  have := valid_fence_eq hv
  omega

/-- A second submission carrying the same fence cannot extend the lease twice:
it either replays to the same record or is rejected. -/
theorem no_double_extend {l r l'} (h : renew? period l r = some l')
    (hr : ¬ isReplay l r) (r2 : Renew) (hf : r2.fence = r.fence) :
    ∀ l2, renew? period l' r2 = some l2 → l2.deadline ≤ l'.deadline := by
  obtain ⟨hv, hl⟩ := renew?_some_of_valid h hr
  subst hl
  intro l2 h2
  by_cases hr2 : isReplay (renewed period l r) r2
  · have hl2 : l2 = renewed period l r := renew?_some_of_replay h2 hr2
    rw [hl2]
    exact Nat.le_refl _
  · obtain ⟨hv2, rfl⟩ := renew?_some_of_valid h2 hr2
    exfalso
    have hfence := valid_fence_eq hv2
    have hfr : r.fence = l.deadline := valid_fence_eq hv
    have hlt : l.deadline < r.now + r.duration := hv.2.2.2.2.2.2
    simp only [renewed] at hfence
    omega

/-- Renewal strictly requires `now < deadline`. -/
theorem renew_before_deadline {l r l'} (h : renew? period l r = some l')
    (hr : ¬ isReplay l r) : r.now < l.deadline := by
  obtain ⟨hv, -⟩ := renew?_some_of_valid h hr
  exact hv.2.2.2.2.1

/-- At the exact deadline instant, renewal is rejected: the boundary is
half-open (`now < deadline`). -/
theorem renew_at_deadline_rejected {l r} (hnow : r.now = l.deadline) :
    ¬ validRenew l r := by
  intro hv
  have := hv.2.2.2.2.1
  omega

/-- At the exact deadline instant, expiry fires: the timer boundary is closed
(`deadline ≤ time`). -/
theorem expire_at_deadline_fires {l : Lease} (h : l.phase = .active) (t : Nat)
    (ht : t = l.deadline) :
    (expire l { armed := l.deadline, time := t }).phase = .expired := by
  have ht' : t = l.deadline := ht
  subst ht'
  unfold expire
  rw [if_pos]
  exact ⟨h, rfl, Nat.le_refl _⟩

/-- The same-instant boundary, both directions in one statement: a renewal
stamped exactly at the deadline is invalid, while an active lease ticked at the
deadline becomes expired. -/
theorem boundary_same_instant {l r} (hnow : r.now = l.deadline)
    (hactive : l.phase = .active) :
    (¬ validRenew l r) ∧
      (expire l { armed := l.deadline, time := l.deadline }).phase = .expired := by
  constructor
  · exact renew_at_deadline_rejected hnow
  · exact expire_at_deadline_fires hactive l.deadline rfl

/-- A request arriving at or after the deadline is rejected. -/
theorem late_renew_rejected {l r} (h : l.deadline ≤ r.now) : ¬ validRenew l r := by
  intro hv
  have := hv.2.2.2.2.1
  omega

/-- The exact instant at which a lease becomes due: renewal requires
`now < deadline`, expiry requires `deadline ≤ time`, so no single instant both
accepts a renewal and expires the lease. -/
theorem expire_same_instant_disjoint {l r e} (hv : validRenew l r)
    (_he : e.armed = l.deadline) (htime : e.time = r.now) :
    expire l e = l := by
  have hlt : r.now < l.deadline := hv.2.2.2.2.1
  unfold expire
  rw [if_neg]
  rintro ⟨-, h1, h2⟩
  omega

end Renewal

/-! ## Revocation and expiry -/

section Terminal

variable {period : Nat}

theorem revoke_deadline (l : Lease) :
    (revoke period l).deadline = l.deadline := by
  unfold revoke
  split <;> rfl

theorem expire_deadline (l : Lease) (e : Expiry) :
    (expire l e).deadline = l.deadline := by
  unfold expire
  split <;> rfl

theorem revoke_phase_of_active {l} (h : l.phase = .active) :
    (revoke period l).phase = .revoked := by
  unfold revoke
  rw [if_pos h]

theorem revoke_epoch_of_active {l} (h : l.phase = .active) :
    (revoke period l).epoch = nextEpoch period l.epoch := by
  unfold revoke
  rw [if_pos h]

/-- Revocation is idempotent: a duplicate revoke is a no-op. -/
theorem revoke_idempotent (l : Lease) :
    revoke period (revoke period l) = revoke period l := by
  unfold revoke
  by_cases h : l.phase = .active
  · rw [if_pos h]
    have h' : ¬ (Phase.revoked = Phase.active) := by simp
    rw [if_neg h']
  · rw [if_neg h, if_neg h]

/-- An expiry armed for a deadline below the current one is inert, at any
instant. -/
theorem expire_inert_of_armed_lt {l e} (h : e.armed < l.deadline) :
    expire l e = l := by
  unfold expire
  rw [if_neg]
  rintro ⟨-, h1, -⟩
  omega

/-- Once a renewal is accepted, any timer armed at the superseded deadline is
inert.  This is the ordering guarantee between a valid renewal and an old
expiry event, regardless of when (or whether) the timer fires. -/
theorem renewal_beats_old_expiry {l r l'} (h : renew? period l r = some l')
    (hr : ¬ isReplay l r) (e : Expiry) (he : e.armed ≤ l.deadline) :
    expire l' e = l' := by
  apply expire_inert_of_armed_lt
  have := renew_deadline_gt h hr
  omega

/-- A terminal lease is unchanged by every event. -/
theorem step_of_terminal {l : Lease} (h : l.phase ≠ .active) (e : Event) :
    step period l e = l := by
  cases e with
  | renew r =>
      show (renew? period l r).getD l = l
      rw [renew?_none_of_not_active h]
      rfl
  | revoke =>
      show revoke period l = l
      unfold revoke
      rw [if_neg h]
  | expire e =>
      show expire l e = l
      unfold expire
      rw [if_neg]
      rintro ⟨h1, -, -⟩
      exact h h1

/-- Terminal phases are absorbing under arbitrary event traces. -/
theorem run_of_terminal {l : Lease} (h : l.phase ≠ .active) (es : List Event) :
    run period l es = l := by
  induction es generalizing l with
  | nil => rfl
  | cons e es ih =>
      show run period (step period l e) es = l
      rw [step_of_terminal h]
      exact ih h

/-- No late request, replay or timer can revive a revoked lease. -/
theorem revoked_never_revived {l : Lease} (h : l.phase = .active) (es : List Event) :
    run period (revoke period l) es = revoke period l := by
  apply run_of_terminal
  rw [revoke_phase_of_active h]
  simp

/-- A lease that has reached its deadline and ticked into `expired` stays
expired under every later event. -/
theorem expired_never_revived {l : Lease} (h : l.phase = .active) (t : Nat)
    (ht : l.deadline ≤ t) (es : List Event) :
    run period (tick l t) es = tick l t := by
  apply run_of_terminal
  show (expire l { armed := l.deadline, time := t }).phase ≠ Phase.active
  unfold expire
  rw [if_pos]
  · simp
  · exact ⟨h, rfl, ht⟩

/-- The compound guarantee requested for the tenant.  If the current record is
revoked (or expired), then no trace of late events can produce an active record;
specifically no late renewal revives it. -/
theorem terminal_stays_terminal {l : Lease} (h : l.phase ≠ .active) (es : List Event) :
    (run period l es).phase ≠ .active := by
  rw [run_of_terminal h]
  exact h

/-- An idempotent replay leaves the record untouched, so it cannot extend the
deadline and cannot revive a terminal lease by pretending to be a replay. -/
theorem replay_is_identity {l r l'} (h : renew? period l r = some l')
    (hr : isReplay l r) : l' = l :=
  renew?_some_of_replay h hr

/-- A renewal that is accepted but is *not* a replay extends the lease; the only
accepted non-extending outcome is a replay of the last request id. -/
theorem accepted_extends_or_replays {l r l'} (h : renew? period l r = some l') :
    l' = l ∨ l.deadline < l'.deadline := by
  by_cases hr : isReplay l r
  · exact Or.inl (renew?_some_of_replay h hr)
  · exact Or.inr (renew_deadline_gt h hr)


end Terminal

/-! ## Clock monotonicity -/

section Clock

variable {period : Nat}

/-- A renewal never moves the deadline backwards. -/
theorem renew?_deadline_ge (l : Lease) (r : Renew) :
    l.deadline ≤ ((renew? period l r).getD l).deadline := by
  by_cases hrep : isReplay l r
  · have h : renew? period l r = some l := by
      unfold renew?
      rw [if_pos hrep]
    rw [h]
    simp
  · by_cases hv : validRenew l r
    · have h : renew? period l r = some (renewed period l r) := by
        unfold renew?
        rw [if_neg hrep, if_pos hv]
      rw [h]
      simp only [Option.getD_some, renewed]
      exact Nat.le_of_lt hv.2.2.2.2.2.2
    · have h : renew? period l r = none := by
        unfold renew?
        rw [if_neg hrep, if_neg hv]
      rw [h]
      simp

/-- Deadlines never decrease under any single event, whatever instants the
request or timer carries.  This is the clock-rollback invariant. -/
theorem step_deadline_mono (l : Lease) (e : Event) :
    l.deadline ≤ (step period l e).deadline := by
  cases e with
  | renew r =>
      show l.deadline ≤ ((renew? period l r).getD l).deadline
      exact renew?_deadline_ge l r
  | revoke =>
      show l.deadline ≤ (revoke period l).deadline
      rw [revoke_deadline]
      exact Nat.le_refl _
  | expire e =>
      show l.deadline ≤ (expire l e).deadline
      rw [expire_deadline]
      exact Nat.le_refl _

/-- Deadlines never decrease along an entire trace. -/
theorem deadline_mono_run (l : Lease) (es : List Event) :
    l.deadline ≤ (run period l es).deadline := by
  induction es generalizing l with
  | nil => exact Nat.le_refl _
  | cons e es ih =>
      show l.deadline ≤ (run period (step period l e) es).deadline
      exact Nat.le_trans (step_deadline_mono l e) (ih (step period l e))

/-- If the deadline strictly exceeds `d`, it keeps strictly exceeding `d` after
any trace. -/
theorem run_deadline_gt_of_gt {l : Lease} {d : Nat} (h : d < l.deadline)
    (es : List Event) : d < (run period l es).deadline :=
  Nat.lt_of_lt_of_le h (deadline_mono_run l es)

end Clock

/-! ## Epoch wrap-around -/

section Wrap

/-- Epochs of well-formed leases stay below `period`. -/
def WF (period : Nat) (l : Lease) : Prop := l.epoch < period

theorem nextEpoch_lt {period e : Nat} (hp : 0 < period) (he : e < period) :
    nextEpoch period e < period := by
  unfold nextEpoch
  split
  · omega
  · omega

theorem nextEpoch_add_one {period e : Nat} (he : e + 1 < period) :
    nextEpoch period e = e + 1 := by
  unfold nextEpoch
  rw [if_pos he]

theorem nextEpoch_wrap_point {period e : Nat} (he : e + 1 = period) :
    nextEpoch period e = 0 := by
  unfold nextEpoch
  rw [if_neg (by omega)]

/-- A private iterate so the development needs no Mathlib. -/
def iter (f : Nat → Nat) : Nat → Nat → Nat
  | 0, x => x
  | k + 1, x => f (iter f k x)

theorem iter_succ (f : Nat → Nat) (k x : Nat) :
    iter f (k + 1) x = f (iter f k x) := rfl

theorem iter_add (f : Nat → Nat) (a b x : Nat) :
    iter f (a + b) x = iter f b (iter f a x) := by
  induction b generalizing x with
  | zero => rfl
  | succ b ih =>
      rw [Nat.add_succ, iter_succ, ih, iter_succ]

/-- Below the wrap point, `k` steps add `k`. -/
theorem nextEpoch_iterate_add {period e k : Nat} (hk : e + k < period) :
    iter (nextEpoch period) k e = e + k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [iter_succ, ih (by omega)]
      unfold nextEpoch
      rw [if_pos (by omega)]
      omega

/-- Exactly `period - e` steps from `e` wrap around to `0`. -/
theorem nextEpoch_iterate_to_zero {period e : Nat} (he : e < period) :
    iter (nextEpoch period) (period - e) e = 0 := by
  cases h : period - e with
  | zero => omega
  | succ k =>
      rw [iter_succ]
      have hk : e + k < period := by omega
      rw [nextEpoch_iterate_add hk]
      unfold nextEpoch
      rw [if_neg (by omega)]

/-- From `0`, `e` steps reach `e` without wrapping. -/
theorem nextEpoch_iterate_from_zero {period e : Nat} (he : e < period) :
    iter (nextEpoch period) e 0 = e := by
  have := nextEpoch_iterate_add (period := period) (e := 0) (k := e) (by omega)
  simpa using this

/-- After `period` renewals the generation counter returns to where it
started. -/
theorem nextEpoch_iterate_period {period e : Nat} (_hp : 0 < period) (he : e < period) :
    iter (nextEpoch period) period e = e := by
  have h : iter (nextEpoch period) ((period - e) + e) e = e := by
    rw [iter_add, nextEpoch_iterate_to_zero he, nextEpoch_iterate_from_zero he]
  rwa [show period - e + e = period by omega] at h

/-- The epoch really does wrap: at the wrap point the successor is `0`, so an
epoch comparison alone cannot distinguish generation `period - 1` from the new
generation. -/
theorem epoch_wraps {period e : Nat} (hp : 0 < period) (he : e + 1 = period) :
    nextEpoch period e = 0 ∧ nextEpoch period (period - 1) = 0 := by
  constructor
  · exact nextEpoch_wrap_point he
  · apply nextEpoch_wrap_point
    omega

/-- The fence closes the wrap-around hole.  Consider a lease that has been
renewed `period` times: its epoch equals the starting epoch, but any request
that echoes the *starting* deadline as its fence is strictly stale and is
rejected.  (The replay branch is excluded because a replayed request id
returns the record unchanged, so it cannot extend either.) -/
theorem renew_fence_closes_wrap {l : Lease} {startDeadline : Nat}
    (hstart : startDeadline < l.deadline) (r : Renew)
    (hfence : r.fence = startDeadline) :
    ¬ validRenew l r := by
  apply stale_fence_rejected
  omega

end Wrap

end Lease
