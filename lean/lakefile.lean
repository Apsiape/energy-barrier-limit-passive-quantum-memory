import Lake
open Lake DSL
package EnergyBarrier where
  moreLeanArgs := #["-j1", "-M6144"]
require mathlib from git "https://github.com/leanprover-community/mathlib4" @ "56a005855ea17e0b0958f73ec801ae140b0a1679"
lean_lib FiniteLean where
  leanOptions := #[⟨`autoImplicit, false⟩]
lean_lib Statements
lean_lib Hypotheses
lean_lib Barrier
lean_lib Challenge
@[default_target] lean_lib Solution
