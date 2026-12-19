import Barrier.KimGram

noncomputable section
open Matrix TwoD Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]

open scoped ComplexConjugate
open SquareTrace
namespace Kim
variable {ρ : Op (A × S × B)}


open Example

theorem split_edge {z : ℂ} (hz : z.re = 0) :
    1-z = edgePoint 0 + edgePoint (-z.im) ∧
    1-z = edgePoint (-z.im) + edgePoint 0 := by
  have he : 1-z = edgePoint 0 + edgePoint (-z.im) := by
    apply Complex.ext <;> simp [hz,edgePoint]; norm_num
  exact ⟨he,he.trans (add_comm _ _)⟩

theorem left_factor (h : State ρ) (hp : ρ.PosDef) {z : ℂ} (hz : z.re = 0)
    (L : Op (A × S)) :
    hs (mpow (dropR (dropL ρ)) (-edgePoint 0) *
      dropL (mpow (leftTwo ρ) (1-z)*L)) ≤ ‖L‖ := by
  obtain ⟨ha,_,hs⟩ := h.full_marginals hp
  rw [(split_edge hz).1,mpow_add,Matrix.mul_assoc]
  apply (reduce_left _ _ _ ?_).trans
  · apply (hs_right _ _).trans
    rw [TwoD.hs,mpow_unit h.pair ha,Real.sqrt_one,one_mul]
  rw [mpow_gram' ha,show dropL (leftTwo ρ) = dropR (dropL ρ) from QIT.ptrL_margAB ρ]
  exact mpow_cancel hs _

theorem right_factor (h : State ρ) (hp : ρ.PosDef) {z : ℂ} (hz : z.re = 0)
    (R : Op (S × B)) :
    hs (dropR (R*mpow (dropL ρ) (1-z)) *
      mpow (dropR (dropL ρ)) (-edgePoint (-z.im))) ≤ ‖R‖ := by
  obtain ⟨_,hb,hs⟩ := h.full_marginals hp
  rw [(split_edge hz).2,mpow_add,← Matrix.mul_assoc]
  apply (reduce_right _ _ _ ?_).trans
  · apply (hs_left _ _).trans
    rw [TwoD.hs,mpow_unit h.right hb,Real.sqrt_one,mul_one]
  have he := mpow_cancel hs z.im
  rw [mpow_adj,map_neg,edge_flip] at he
  rw [mpow_gram hb,mpow_adj,map_neg,edge_flip,neg_neg]
  exact he

theorem atom_bound (h : State ρ) (hp : ρ.PosDef) {z : ℂ} (hz : z.re = 0)
    (L : Op (A × S)) (R : Op (S × B)) :
    ‖trace (combined ρ (1-z) * (onAS B L * onSB A R))‖ ≤ ‖L‖ * ‖R‖ := by
  rw [combined_eq,← Matrix.mul_assoc,Matrix.mul_assoc _ (onAS B _) (onAS B L),← map_mul,
    trace_mul_comm _ (onSB A R),← Matrix.mul_assoc,← Matrix.mul_assoc,← map_mul,tr_overlap]
  have he : -(1-z) = -edgePoint (-z.im) + -edgePoint 0 := by
    rw [(split_edge hz).1,neg_add_rev]
  rw [he,mpow_add,← Matrix.mul_assoc _ _ (mpow _ (-edgePoint 0)),← Matrix.mul_assoc,
    trace_mul_comm _ (mpow _ (-edgePoint 0)),← Matrix.mul_assoc]
  exact (cs _ _).trans (mul_le_mul (left_factor h hp hz L) (right_factor h hp hz R)
    (hs_nn _) (norm_nonneg _))

end Kim
end Barrier

