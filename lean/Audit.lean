import Lease.Theorems

/-! Axiom audit: compile-time `#print axioms` for every headline theorem.  If a
proof is completed with `sorry` or `native_decide`, its `sorryAx`/extra axiom
shows up in this file's build log and the review can reject it. -/

namespace Lease

#print axioms renew_deadline_gt
#print axioms renewal_beats_old_expiry
#print axioms revoked_never_revived
#print axioms expired_never_revived
#print axioms terminal_stays_terminal
#print axioms deadline_mono_run
#print axioms no_double_extend
#print axioms revoke_idempotent
#print axioms boundary_same_instant
#print axioms nextEpoch_iterate_period
#print axioms epoch_wraps
#print axioms renew_fence_closes_wrap
#print axioms expire_same_instant_disjoint
#print axioms late_renew_rejected
#print axioms replay_is_identity
#print axioms accepted_extends_or_replays

end Lease
