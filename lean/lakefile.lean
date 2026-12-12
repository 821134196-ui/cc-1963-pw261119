import Lake
open Lake DSL

package leaseProofs

lean_lib Lease

@[default_target]
lean_exe check where
  root := `Check
