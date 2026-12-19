import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Barrier.StripBox
import Barrier.Orders
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

noncomputable section
open Set Filter Topology MeasureTheory Matrix TwoD
open scoped Real ENNReal
namespace Barrier

/-- Uniform time in the comparison of doubled cuts. -/
def edgeLaw : Measure ℝ := (2:ℝ≥0∞)⁻¹ • volume.restrict (Ioc (-1:ℝ) 1)

instance : IsProbabilityMeasure edgeLaw where
  measure_univ := by
    simp [edgeLaw,Real.volume_Ioc]
    norm_num
    exact ENNReal.inv_mul_cancel (by norm_num) (by simp)

theorem edgeLaw_integral (g : ℝ → ℝ) :
    ∫ t, g t ∂edgeLaw = (∫ t in (-1:ℝ)..1, g t) / 2 := by
  rw [intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),edgeLaw,
    MeasureTheory.integral_smul_measure]
  simp [div_eq_inv_mul]

theorem edgeLaw_integrable {g : ℝ → ℝ} (hg : Continuous g) : Integrable g edgeLaw :=
  (hg.integrableOn_Icc.mono_set Ioc_subset_Icc_self).smul_measure (by simp)

theorem Strip.average {f : ℂ → ℂ} {x : ℝ} (hf : Differentiable ℂ f)
    (h0 : f 0 = 1) (hd : HasDerivAt f (-(x:ℂ)) 0)
    (hb : ∃ b : ℝ, ∀ z ∈ band, ‖f z‖ ≤ b) (hx : 0 ≤ x)
    (hl : ∀ z : ℂ, z.re = 0 → (f z).re ≤ 1)
    (hr : ∀ t, 0 ≤ 1 - (f (edgePoint t)).re) :
    (∫ t in (-1:ℝ)..1, 1 - (f (edgePoint t)).re) ≤ Real.cosh π ^ 2 * (2 * (x/π)) := by
  have he (t : ℝ) : line (1/2) t = edgePoint t := by
    exact Complex.ext (line_re _ _) (line_im _ _)
  have hh := regular_holo hf x
  have hc := line_cont hh (show (1/2:ℝ) ∈ Icc 0 (1/2) by norm_num)
  have hp (t : ℝ) : 0 ≤ (regular f x (line (1/2) t)).re := by
    rw [right_regular h0 hd,he]
    exact div_nonneg (hr t) (sq_nonneg _)
  have hi : (∫ t in (-1:ℝ)..1, (regular f x (line (1/2) t)).re) ≤ 2 * (x/π) := by
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨b,hb⟩ := hb
    obtain ⟨T,hT,hs⟩ := horizontal h0 hd hb hx hε
    rw [add_comm]
    exact box hh hT hs (fun t ht => left_regular h0 hd hl ht) hp
  apply le_trans _ (mul_le_mul_of_nonneg_left hi (sq_nonneg _))
  rw [← intervalIntegral.integral_const_mul]
  have hv : Continuous (fun t => 1 - (f (edgePoint t)).re) := by
    simp_rw [← he]
    unfold line
    have := hf.continuous
    fun_prop
  apply intervalIntegral.integral_mono_on (by norm_num) (hv.intervalIntegrable _ _)
    ((continuous_const.mul (Complex.continuous_re.comp hc)).intervalIntegrable _ _)
  intro t ht
  have hu : |π*t| ≤ π := by
    rw [abs_mul,abs_of_pos Real.pi_pos]
    exact mul_le_of_le_one_right Real.pi_pos.le (abs_le.mpr ht)
  have hy : Real.cosh (π*t) ≤ Real.cosh π := by
    rw [Real.cosh_le_cosh,abs_of_pos Real.pi_pos]
    exact hu
  have hz := Real.cosh_pos (π*t)
  apply le_trans _ (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hz.le hy 2) (hp t))
  rw [right_regular h0 hd,he,mul_div_cancel₀ _ (by positivity : Real.cosh (π*t)^2 ≠ 0)]

end Barrier

