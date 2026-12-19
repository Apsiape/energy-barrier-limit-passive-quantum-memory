import Barrier.LineSplit

/-! Lemma 4.4, the change of variables t = v - y/2 on the middle line: for a continuous
nonnegative integrand, the weighted line integral bounds the integral over |t| ≤ 1 of the
b(t)² integrals with weight e^{-3π|y|}, up to the factor e^{-2π}. Stated with lower integrals,
so no integrability of the b(t)² integrands is presupposed. -/

noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal
namespace Barrier.Production
set_option linter.unusedSectionVars false

theorem inv_cosh_ge (x : ℝ) : Real.exp (-|x|) ≤ 1 / Real.cosh x := by
  have hc := Real.cosh_pos x
  rw [le_div_iff₀ hc]
  have h : Real.cosh x ≤ Real.exp |x| := by
    rw [Real.cosh_eq]
    have h1 : Real.exp x ≤ Real.exp |x| := Real.exp_le_exp.mpr (le_abs_self x)
    have h2 : Real.exp (-x) ≤ Real.exp |x| := Real.exp_le_exp.mpr (neg_le_abs x)
    linarith
  calc Real.exp (-|x|) * Real.cosh x ≤ Real.exp (-|x|) * Real.exp |x| :=
        mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add]; simp

theorem shear_weight {t y : ℝ} (ht : |t| ≤ 1) :
    Real.exp (-(2 * Real.pi)) * Real.exp (-(3 * Real.pi) * |y|) ≤
      1 / Real.cosh (2 * Real.pi * (t + y/2)) * (1 / Real.cosh (Real.pi * y) ^ 2) := by
  have hpi := Real.pi_pos
  have h1 : Real.exp (-(2 * Real.pi + Real.pi * |y|)) ≤ 1 / Real.cosh (2 * Real.pi * (t + y/2)) := by
    refine le_trans ?_ (inv_cosh_ge _)
    apply Real.exp_le_exp.mpr
    have : |2 * Real.pi * (t + y/2)| ≤ 2 * Real.pi + Real.pi * |y| := by
      rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * Real.pi)]
      have h3 : |t + y/2| ≤ |t| + |y| / 2 := by
        calc |t + y/2| ≤ |t| + |y/2| := abs_add_le _ _
          _ = |t| + |y| / 2 := by rw [abs_div, abs_two]
      nlinarith
    linarith
  have h2 : Real.exp (-(2 * Real.pi * |y|)) ≤ 1 / Real.cosh (Real.pi * y) ^ 2 := by
    have h4 := inv_cosh_ge (Real.pi * y)
    rw [abs_mul, abs_of_pos hpi] at h4
    have h5 : Real.exp (-(2 * Real.pi * |y|)) = Real.exp (-(Real.pi * |y|)) ^ 2 := by
      rw [← Real.exp_nat_mul]; ring_nf
    rw [h5, one_div, ← inv_pow, ← one_div]
    exact pow_le_pow_left₀ (Real.exp_pos _).le h4 2
  calc Real.exp (-(2 * Real.pi)) * Real.exp (-(3 * Real.pi) * |y|) =
      Real.exp (-(2 * Real.pi + Real.pi * |y|)) * Real.exp (-(2 * Real.pi * |y|)) := by
        rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    _ ≤ _ := mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)

/-- The shear t = v - y/2 and the weight comparison on |t| ≤ 1. -/
theorem shear {Q : ℝ → ℝ → ℝ} (hQ : Continuous (Function.uncurry Q)) (h0 : ∀ y v, 0 ≤ Q y v)
    (hv : ∀ y, Integrable (fun v => Q y v / Real.cosh (2 * Real.pi * v)))
    (hy : Integrable (fun y => (∫ v, Q y v / Real.cosh (2 * Real.pi * v)) *
      (1 / Real.cosh (Real.pi * y) ^ 2))) :
    ENNReal.ofReal (Real.exp (-(2 * Real.pi))) *
        ∫⁻ t in Icc (-1:ℝ) 1, ∫⁻ y, ENNReal.ofReal (Real.exp (-(3 * Real.pi) * |y|) * Q y (t + y/2)) ≤
      ENNReal.ofReal (∫ y, (∫ v, Q y v / Real.cosh (2 * Real.pi * v)) *
        (1 / Real.cosh (Real.pi * y) ^ 2)) := by
  set w : ℝ → ℝ := fun y => 1 / Real.cosh (Real.pi * y) ^ 2 with hwdef
  set g : ℝ → ℝ → ℝ := fun y v => Q y v / Real.cosh (2 * Real.pi * v) with hgdef
  have hw0 : ∀ y, 0 ≤ w y := fun y => by positivity
  have hg0 : ∀ y v, 0 ≤ g y v := fun y v => div_nonneg (h0 y v) (Real.cosh_pos _).le
  have hwc : Continuous w := line_weight_cont
  have hgc : Continuous (Function.uncurry g) := by
    refine hQ.div (by fun_prop) fun p => (Real.cosh_pos _).ne'
  -- step 1: the outer Bochner integral as a lower integral
  have s1 : ENNReal.ofReal (∫ y, (∫ v, g y v) * w y) =
      ∫⁻ y, ENNReal.ofReal ((∫ v, g y v) * w y) :=
    ofReal_integral_eq_lintegral_ofReal hy
      (Eventually.of_forall fun y => mul_nonneg (integral_nonneg fun v => hg0 y v) (hw0 y))
  -- step 2: the inner integral as a lower integral
  have s2 : ∀ y, ENNReal.ofReal ((∫ v, g y v) * w y) = ∫⁻ v, ENNReal.ofReal (g y v * w y) := by
    intro y
    rw [← integral_mul_const]
    exact ofReal_integral_eq_lintegral_ofReal ((hv y).mul_const _)
      (Eventually.of_forall fun v => mul_nonneg (hg0 y v) (hw0 y))
  -- step 3: translation in v
  have s3 : ∀ y, ∫⁻ v, ENNReal.ofReal (g y v * w y) =
      ∫⁻ t, ENNReal.ofReal (g y (t + y/2) * w y) :=
    fun y => (lintegral_add_right_eq_self (fun v => ENNReal.ofReal (g y v * w y)) (y/2)).symm
  -- step 4: Tonelli
  have hG : Measurable (Function.uncurry fun y t => ENNReal.ofReal (g y (t + y/2) * w y)) := by
    have hc : Continuous (Function.uncurry fun y t => ENNReal.ofReal (g y (t + y/2) * w y)) := by
      refine ENNReal.continuous_ofReal.comp ?_
      exact (hgc.comp (continuous_fst.prodMk (continuous_snd.add (continuous_fst.div_const 2)))).mul
        (hwc.comp continuous_fst)
    exact hc.measurable
  have s4 : ∫⁻ y, ∫⁻ t, ENNReal.ofReal (g y (t + y/2) * w y) =
      ∫⁻ t, ∫⁻ y, ENNReal.ofReal (g y (t + y/2) * w y) :=
    lintegral_lintegral_swap hG.aemeasurable
  -- step 5: the weight comparison on |t| ≤ 1
  have s5 : ∀ t ∈ Icc (-1:ℝ) 1,
      ENNReal.ofReal (Real.exp (-(2 * Real.pi))) *
          ∫⁻ y, ENNReal.ofReal (Real.exp (-(3 * Real.pi) * |y|) * Q y (t + y/2)) ≤
        ∫⁻ y, ENNReal.ofReal (g y (t + y/2) * w y) := by
    intro t ht
    have ht' : |t| ≤ 1 := abs_le.mpr ht
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun y => ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    apply ENNReal.ofReal_le_ofReal
    have hw := shear_weight (y := y) ht'
    have hq := h0 y (t + y/2)
    simp only [g, w]
    calc Real.exp (-(2 * Real.pi)) * (Real.exp (-(3 * Real.pi) * |y|) * Q y (t + y / 2)) =
        (Real.exp (-(2 * Real.pi)) * Real.exp (-(3 * Real.pi) * |y|)) * Q y (t + y / 2) := by ring
      _ ≤ (1 / Real.cosh (2 * Real.pi * (t + y/2)) * (1 / Real.cosh (Real.pi * y) ^ 2)) *
          Q y (t + y / 2) := mul_le_mul_of_nonneg_right hw hq
      _ = Q y (t + y / 2) / Real.cosh (2 * Real.pi * (t + y / 2)) *
          (1 / Real.cosh (Real.pi * y) ^ 2) := by ring
  calc ENNReal.ofReal (Real.exp (-(2 * Real.pi))) *
        ∫⁻ t in Icc (-1:ℝ) 1, ∫⁻ y, ENNReal.ofReal (Real.exp (-(3 * Real.pi) * |y|) * Q y (t + y/2))
      = ∫⁻ t in Icc (-1:ℝ) 1, ENNReal.ofReal (Real.exp (-(2 * Real.pi))) *
          ∫⁻ y, ENNReal.ofReal (Real.exp (-(3 * Real.pi) * |y|) * Q y (t + y/2)) :=
        (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    _ ≤ ∫⁻ t in Icc (-1:ℝ) 1, ∫⁻ y, ENNReal.ofReal (g y (t + y/2) * w y) :=
        setLIntegral_mono' measurableSet_Icc s5
    _ ≤ ∫⁻ t, ∫⁻ y, ENNReal.ofReal (g y (t + y/2) * w y) := setLIntegral_le_lintegral _ _
    _ = ∫⁻ y, ∫⁻ t, ENNReal.ofReal (g y (t + y/2) * w y) := s4.symm
    _ = ∫⁻ y, ENNReal.ofReal ((∫ v, g y v) * w y) := by
        refine lintegral_congr fun y => ?_
        rw [s2, s3]
    _ = ENNReal.ofReal (∫ y, (∫ v, g y v) * w y) := s1.symm

end Barrier.Production
