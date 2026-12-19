import Barrier.RandomOrder

noncomputable section
open Matrix TwoD Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]

open Filter Topology SquareTrace
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

variable {m q k n N : ℕ}


/-- Finite form of sampling unused systems. The number of available
slots is chosen before the ensemble and its classical alphabet. -/
theorem sample_cq : SampleCQ := by
  intro U _ _ _ q hq ε hε
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show q ≠ 0 by omega)
  let δ := ε / 2
  have hd : 0 < δ := half_pos hε
  obtain ⟨P,K,hk,hg⟩ := deficit_gain U m hd
  obtain ⟨B,_,hb⟩ := purity_budget U
  obtain ⟨l,hl⟩ := exists_nat_gt (K * (m+1:ℝ) * B / δ)
  rw [div_lt_iff₀ hd] at hl
  refine ⟨l*m,?_⟩
  intro J _ _ X hx hs
  have ht : trial (averageOrders X) (m+1) (l*m) (2*δ) := by
    by_contra hf
    let i : Fin (m+1+l*m) := ⟨0,by omega⟩
    have hu := averageOrders_pos hx
    have hv := averageOrders_state hx hs
    have hh := symmetric_step P hk hg hb l _ hu hv (averageOrders_symm X) hf i
    have hn := (potential_any hu hv hb i).1
    have hp : 0 ≤ K * (m+1:ℝ) * potential (averageOrders X) i := by positivity
    linarith
  rw [show 2*δ = ε by unfold δ; ring] at ht
  exact deterministic_trial hx ht

theorem TheoremE : TheoremE_statement := theoremE_of_cq sample_cq

end Barrier


