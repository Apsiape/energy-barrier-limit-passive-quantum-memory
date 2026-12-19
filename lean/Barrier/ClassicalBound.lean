import Barrier.Auxiliary

noncomputable section
open Matrix TwoD Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]

open Filter Topology SquareTrace
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

variable {C D E F : Type} [Fintype C] [Fintype D] [Fintype E] [Fintype F]
  [DecidableEq C] [DecidableEq D] [DecidableEq E] [DecidableEq F]

/-- Upper bound for the total measured information from three ensemble
identities. The first family keeps A and both parts of the right register.
The second family can keep a different left system C. -/
theorem ensemble_information (P : POVM E)
    {X : J → I → Op ((A × B) × E)} {Y : J → I → Op (C × B × E)}
    (hx : ∀ z a, (X z a).PosSemidef) (hy : ∀ z a, (Y z a).PosSemidef)
    {σ : Op (C × B × E)} (hs : State σ) (hsum : ∑ z, ∑ a, Y z a = σ)
    (hr : ∀ z a, dropL (regroup (X z a)) = dropL (Y z a)) :
    (∑ z, scoreAfter P (∑ a, X z a)) ≤
      (∑ z, branchH (dropL (regroup (∑ a, X z a)))) - EF σ +
        2 * ∑ a, branchH (∑ z, dropR (dropR (X z a))) := by
  have hi := Finset.sum_le_sum (s := Finset.univ) (fun z _ => forget_meter P (hx z))
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum] at hi
  apply hi.trans
  apply add_le_add
  · apply sub_le_sub_left
    simp_rw [hr]
    let Z (v : J × I) := Y v.1 v.2
    have he : ∑ v, Z v = σ := by rw [Fintype.sum_prod_type]; exact hsum
    have hu := EF_le_branch_right (X := Z) (fun v => hy _ _) (he.symm ▸ hs)
    rw [he,Fintype.sum_prod_type] at hu
    exact hu
  · rw [Finset.sum_comm]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact Finset.sum_le_sum fun a _ => branchH_sum
      (fun z => QIT.ptrR_posSemidef (QIT.ptrR_posSemidef (hx z a)))

theorem accessible {Y : J → I → Op (C × B × E)}
    (hy : ∀ z a, (Y z a).PosSemidef) {σ : Op (C × B × E)}
    (hs : State σ) (hsum : ∑ z, ∑ a, Y z a = σ)
    {d : ℝ} (hc : (∑ z, branchH (∑ a, dropL (Y z a))) - EF σ ≤ d) :
    (∑ z, (branchH (∑ a, dropL (Y z a)) - ∑ a, branchH (dropL (Y z a)))) ≤ d := by
  let Z (v : J × I) := Y v.1 v.2
  have he : ∑ v, Z v = σ := by rw [Fintype.sum_prod_type]; exact hsum
  have hu := EF_le_branch_right (X := Z) (fun v => hy _ _) (he.symm ▸ hs)
  rw [he,Fintype.sum_prod_type] at hu
  rw [Finset.sum_sub_distrib]
  exact (sub_le_sub_left hu _).trans hc

end Barrier


