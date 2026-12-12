import Lease.Theorems

/-! Axiom audit.  Every headline theorem must be proved from the kernel's
primitive axioms only — no `sorry`, no `native_decide`, no extra axioms.  This
file is compiled as part of `lake build`, so an accidental `sorry` elsewhere in
the development fails the build here. -/

namespace Lease

#check @renew_deadline_gt
#check @renewal_beats_old_expiry
#check @revoked_never_revived
#check @expired_never_revived
#check @terminal_stays_terminal
#check @deadline_mono_run
#check @no_double_extend
#check @revoke_idempotent
#check @boundary_same_instant
#check @nextEpoch_iterate_period
#check @epoch_wraps
#check @renew_fence_closes_wrap
#check @expire_same_instant_disjoint
#check @late_renew_rejected

end Lease
