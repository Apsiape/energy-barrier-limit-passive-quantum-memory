import Barrier.ArmRate

noncomputable section
open Matrix TwoD Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]


namespace DoubleCut
variable {C D : Type} [Fintype C] [Fintype D] [DecidableEq C] [DecidableEq D]

open MeasureTheory

def size (A : Type) [Fintype A] := 6 * (1 + Real.log (Fintype.card A))
def factor := 12 * stripConstant ^ (3/8 : ℝ)

variable {ρ : Op (A × S × B)}

theorem pointwise (h : State ρ) (hp : ρ.PosDef) (t : ℝ) :
    cmi (cut (mpow ρ (edgePoint t))) ≤ size A *
      (hsSq (mpow ρ (edgePoint t) - backwardOrder ρ t) ^ (3/8 : ℝ) +
       hsSq (mpow ρ (edgePoint t) - forwardOrder ρ t) ^ (3/8 : ℝ)) := by
  have hn := mpow_unit h hp t
  rw [cut_identity hn,mul_add]
  apply add_le_add (arm_bound hn (backward_norm h hp t) (backward_zero h hp t))
  have he : backwardOrder ρ (-t) = (forwardOrder ρ t)ᴴ := by
    simp only [forwardOrder,backwardOrder,conjTranspose_mul,adj_map,mpow_adj,map_neg,
      edge_flip,Matrix.mul_assoc]
  have hu := arm_bound ((adj_norm _).trans hn) (backward_norm h hp (-t))
    (backward_zero h hp (-t))
  rw [he,← conjTranspose_sub,adj_norm] at hu
  exact hu

theorem cut_cont : Continuous (cut (A := A) (S := S) (B := B)) := by
  apply continuous_matrix
  intro i j
  simp only [cut,dropL,full,doubled,vecMulVec_apply,Pi.star_apply,vectorize,submatrix_apply,of_apply]
  fun_prop

theorem info_cont {X : ℝ → Op (A × S × B)} (hc : Continuous X) (hn : ∀ t, hsSq (X t) = 1) :
    Continuous (fun t => cmi (cut (X t))) :=
  cmi_continuousOn.comp_continuous (cut_cont.comp hc) (fun t => cut_state (hn t))

theorem power_cont (ρ : Op A) : Continuous (fun t => mpow ρ (edgePoint t)) := by
  have hd : Differentiable ℂ (mpow ρ) :=
    fun z => (hasDerivAt_exp_smul_const (QIT.mlog ρ) z).differentiableAt
  exact hd.continuous.comp edgePoint_cont

theorem mean_part {f : ℝ → ℝ} (hc : Continuous f) (hn : ∀ t, 0 ≤ f t)
    {x : ℝ} (hm : (∫ t, f t ∂edgeLaw) ≤ stripConstant * x) :
    (∫ t, f t ^ (3/8 : ℝ) ∂edgeLaw) ≤ (stripConstant * x) ^ (3/8 : ℝ) :=
  (edge_rpow hc hn (by norm_num) (by norm_num)).trans
    (Real.rpow_le_rpow (integral_nonneg hn) hm (by norm_num))

theorem faithful (h : State ρ) (hp : ρ.PosDef) :
    (∫ t, cmi (cut (mpow ρ (edgePoint t))) ∂edgeLaw) ≤
      factor * (1 + Real.log (Fintype.card A)) * cmi ρ ^ (3/8 : ℝ) := by
  have := h.left.inhabited
  have hs : 0 ≤ size A := by unfold size; have := logDim_nonneg A; positivity
  obtain ⟨hb,hb'⟩ := (backward_trace h hp).mean (mpow_unit h hp) h.cmi_nonneg
  obtain ⟨hf,hf'⟩ := (forward_trace h hp).mean (mpow_unit h hp) h.cmi_nonneg
  have hb'' := hb.rpow_const (fun _ => Or.inr (by norm_num : (0:ℝ) ≤ 3/8))
  have hf'' := hf.rpow_const (fun _ => Or.inr (by norm_num : (0:ℝ) ≤ 3/8))
  apply (integral_mono (edgeLaw_integrable (info_cont (power_cont ρ) (mpow_unit h hp)))
    (edgeLaw_integrable (continuous_const.mul (hb''.add hf''))) (pointwise h hp)).trans
  simp only [Pi.mul_apply,Pi.add_apply]
  rw [integral_const_mul,integral_add (edgeLaw_integrable hb'') (edgeLaw_integrable hf'')]
  apply (mul_le_mul_of_nonneg_left (add_le_add
    (mean_part hb (fun _ => overlap_nonneg _) hb')
    (mean_part hf (fun _ => overlap_nonneg _) hf')) hs).trans_eq
  rw [Real.mul_rpow stripConstant_pos.le h.cmi_nonneg]
  unfold factor size
  ring

end DoubleCut
end Barrier

