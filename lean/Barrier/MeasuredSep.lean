import Barrier.ClassicalLift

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


theorem fOne_classical {ρ : Op (A × S × B)} (h : State ρ) (hc : classicalFirst (dropL ρ)) :
    fOne (ends ρ) ≤ 4 * cmi ρ := by
  obtain ⟨σ,hσ,he,hm⟩ := fOne_minimum h.outer
  have ht : purified (ends ρ) σ ≤ 2 * Real.sqrt (cmi ρ) := by
    apply recover_inf h
    intro F
    have hk := sep_lift F h.right hc
    have hh := hm _ hk
    rw [he] at hh
    apply le_trans _ (purified_trim h.joinLeft (h.right.liftLeft F))
    change purified (ends ρ) σ ≤ purified (ends ρ) (ends (regroup (liftLeft F (dropL ρ))))
    exact le_of_sq_le_sq hh (Real.sqrt_nonneg _)
  rw [he]
  apply (pow_le_pow_left₀ (Real.sqrt_nonneg _) ht 2).trans_eq
  rw [mul_pow,Real.sq_sqrt h.cmi_nonneg]
  norm_num

theorem fOne_observe {ρ : Op (A × B × E)} (h : State ρ) (P : POVM E) :
    fOne (leftTwo ρ) ≤ 4 * cmi (observe P ρ) := by
  rw [← observe_forget P ρ]
  exact fOne_classical (h.observed P) (observed_classical P ρ)


theorem fOne_observe_trim {ρ : Op (A × (B × C) × E)} (h : State ρ) (P : POVM E) :
    fOne (leftTwo (leftTwo ρ)) ≤ 4 * cmi (observe P ρ) := by
  have hv := h.observed P
  have hc : classicalFirst (dropL (thinRight (observe P ρ))) := by
    intro i j b d hij
    simp [dropL,thinRight,thinLeft,flipCut,flipCutEquiv,ends,regroup,observe,hij]
  have he : ends (thinRight (observe P ρ)) = leftTwo (leftTwo ρ) := by
    rw [← observe_forget P ρ]
    ext i j
    simp only [ends,thinRight,thinLeft,flipCut,flipCutEquiv,regroup,leftTwo,dropR,
      of_apply,submatrix_apply]
    rw [Finset.sum_comm]
    rfl
  rw [← he]
  exact (fOne_classical hv.thinRight hc).trans
    (mul_le_mul_of_nonneg_left (cmi_thin_right hv) (by norm_num))

end Barrier

