import Barrier.GaussTail
noncomputable section
open Matrix TwoD TwoD.B Set MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier.Multi
open SquareTrace Schatten
set_option linter.unusedSectionVars false
variable {A B D : Type} [Fintype A] [Fintype B] [Fintype D]
  [DecidableEq A] [DecidableEq B] [DecidableEq D]
variable {ρ σ τ X Y T U V : Op A} {a b c u v s t p q r : ℝ}
variable {f g : ℝ → Op A}

theorem weight_pair (x t : ℝ) :
    (weight x)^2 = (Real.exp (t^2))^2 * (weight (x-t) * weight (x+t)) := by
  unfold weight
  rw [mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul, mul_mul_mul_comm
    (Real.sqrt Real.pi)⁻¹ (Real.exp _) _ _, ← Real.exp_add, mul_left_comm (Real.exp _),
    ← Real.exp_add, sq]
  push_cast
  ring_nf

theorem shifted_point (x t : ℝ) (hb : 0 ≤ b) :
    weight x * Real.sqrt b ≤
      Real.exp (t^2) / 2 * (weight (x-t) + weight (x+t)*b) := by
  have h₁ := weight_pos (x-t)
  have h₂ := weight_pos (x+t)
  have h₃ := weight_pos x
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt hb, weight_pair]
  have he := mul_nonneg (sq_nonneg (Real.exp (t^2))) (sq_nonneg (weight (x-t) - weight (x+t)*b))
  rw [← sub_nonneg]
  convert div_nonneg he (by norm_num : (0:ℝ) ≤ 4) using 1
  ring

theorem shifted (t : ℝ) {B : ℝ → ℝ} (hb : ∀ x, 0 ≤ B x) (hi : Integrable B law)
    (hc : (∫ x, B x ∂law) ≤ 1 + 2*c) {φ : ℝ → ℂ}
    (hf : ∀ x ∈ Icc (-a) a, ‖φ x‖ ≤ Real.sqrt (B (x+t))) :
    ‖∫ x, φ x ∂window a‖ ≤ (mass a)⁻¹ * (Real.exp (t^2) * (1+c)) := by
  let E := Real.exp (t^2) / 2
  let m := fun x => E * (weight (x-t) + weight (x+t)*B (x+t))
  have il := weight_int.comp_sub_right t
  have ir := (law_int hi).comp_add_right t
  have im : Integrable m := (il.add ir).const_mul _
  have ie : (∫ x, m x) ≤ Real.exp (t^2) * (1+c) := by
    unfold m
    have h₁ : (∫ x, weight (x-t)) = 1 := by
      simpa [sub_eq_add_neg,weight_mass] using integral_add_right_eq_self (μ := volume) weight (-t)
    have h₂ := integral_add_right_eq_self (μ := volume) (fun x => weight x * B x) t
    rw [integral_const_mul, integral_add il ir, h₁, h₂, ← law_eq]
    apply (mul_le_mul_of_nonneg_left (add_le_add_right hc 1) (by unfold E; positivity : 0 ≤ E)).trans_eq
    unfold E
    ring
  rw [window, ProbabilityTheory.cond, integral_smul_measure, norm_smul,
    Real.norm_of_nonneg ENNReal.toReal_nonneg, ENNReal.toReal_inv]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr measureReal_nonneg)
  rw [law, restrict_withDensity measurableSet_Icc,
    integral_withDensity_eq_integral_toReal_smul weight_meas
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply le_trans _ ((setIntegral_le_integral (s := Icc (-a) a) im
    (Eventually.of_forall (fun x => mul_nonneg (by unfold E; positivity)
      (add_nonneg (weight_pos _).le (mul_nonneg (weight_pos _).le (hb _)))))).trans ie)
  apply norm_integral_le_of_norm_le im.integrableOn
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  rw [ENNReal.toReal_ofReal (weight_pos _).le,norm_smul,Real.norm_of_nonneg (weight_pos _).le]
  exact (mul_le_mul_of_nonneg_left (hf x hx) (weight_pos x).le).trans (shifted_point x t (hb _))


end Barrier.Multi


