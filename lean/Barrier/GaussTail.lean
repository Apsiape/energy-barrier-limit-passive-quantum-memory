import Barrier.GaussLaw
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

def tailCost (a : ℝ) := Real.sqrt 2 * Real.exp (-(a^2)/2)

theorem mass_lower (ha : 0 ≤ a) : 1 - tailCost a ≤ mass a := by
  let U := Icc (-a) a
  let d := (Real.sqrt Real.pi)⁻¹
  let b := Real.exp (-(a^2)/2)
  let q := fun x : ℝ => b * (d * Real.exp (-(1/2) * x^2))
  have hi : Integrable q :=
    ((integrable_exp_neg_mul_sq (by norm_num : (0:ℝ)<1/2)).const_mul d).const_mul b
  have he : (∫ x, q x) = tailCost a := by
    unfold q d tailCost b
    rw [integral_const_mul, integral_const_mul, integral_gaussian,
      show Real.pi / (1/2) = Real.pi * 2 by ring, Real.sqrt_mul Real.pi_pos.le,
      ← mul_assoc (Real.sqrt Real.pi)⁻¹, inv_mul_cancel₀ (by positivity), one_mul, mul_comm]
  have hl : law.real Uᶜ ≤ tailCost a := by
    rw [Measure.real, law_apply measurableSet_Icc.compl, ENNReal.toReal_ofReal
      (integral_nonneg fun x => (weight_pos x).le), ← he]
    apply le_trans _ (setIntegral_le_integral (s := Uᶜ) hi
      (Eventually.of_forall (fun x => by change 0 ≤ q x; unfold q d b; positivity)))
    apply integral_mono_ae weight_int.integrableOn hi.integrableOn
    filter_upwards [ae_restrict_mem measurableSet_Icc.compl] with x hx
    have h : a < |x| := lt_of_not_ge (fun h => hx (abs_le.mp h))
    have hh : a^2 ≤ x^2 := by simpa using pow_le_pow_left₀ ha h.le 2
    unfold weight q b d
    rw [mul_left_comm (Real.exp _), ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
  rw [measureReal_compl measurableSet_Icc, probReal_univ] at hl
  change 1 - tailCost a ≤ law.real U
  linarith

theorem mass_upper (a : ℝ) : mass a ≤ 1 := by
  rw [← probReal_univ (μ := law)]
  exact measureReal_mono (subset_univ _)


end Barrier.Multi


