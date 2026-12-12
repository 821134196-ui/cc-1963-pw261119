import Lease.Theorems

/-! A tiny executable witness: build a lease, renew it, then fire the old
expiry timer and show the lease survives.  Used as a smoke test that the
definitions evaluate. -/

namespace Lease

/-- Concrete example: period 4, lease deadline 10, renewed at 3 for 20 ticks.
The new deadline is 23 and the old timer (armed at 10) must be inert. -/
def demoStart : Lease :=
  { epoch := 0, deadline := 10, phase := .active, lastReq := 0 }

def demoRenew : Renew :=
  { id := 7, epoch := 0, fence := 10, now := 3, duration := 20 }

def demo : Bool :=
  let l1 := (renew? 4 demoStart demoRenew).getD demoStart
  let l2 := expire l1 { armed := 10, time := 11 }
  l1.deadline == 23 && l2.phase == .active &&
  (revoke 4 l1).phase == .revoked && (revoke 4 (revoke 4 l1)) == revoke 4 l1 &&
  -- a stale request cached before the renewal is rejected on its fence
  (renew? 4 l1 { id := 8, epoch := 0, fence := 10, now := 4, duration := 20 }).isNone &&
  -- a replay of the accepted request returns the same record
  (renew? 4 l1 demoRenew).getD l1 == l1

end Lease

def main : IO Unit := do
  if Lease.demo then
    IO.println "OK: renew extends to 23, old timer inert, revoke idempotent"
  else
    IO.println "FAIL"
