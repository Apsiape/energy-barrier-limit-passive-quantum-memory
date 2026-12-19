import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Calculus.DSlope

/-! Cauchy's integral formula on a rectangle, in the boundary form of Mathlib's Cauchy–Goursat
theorem. Needed for the strip interpolation of Lemma 4.4, whose right edge carries only a
weighted L² bound. -/

noncomputable section
open Complex MeasureTheory Set intervalIntegral
open scoped Real Interval
namespace Barrier.Rect

theorem log_neg_of_im_pos {z : ℂ} (h : 0 < z.im) : log (-z) = log z - Real.pi * I := by
  simp only [Complex.log, norm_neg, arg_neg_eq_arg_sub_pi_of_im_pos h]
  push_cast
  ring

theorem log_neg_of_im_neg {z : ℂ} (h : z.im < 0) : log (-z) = log z + Real.pi * I := by
  simp only [Complex.log, norm_neg, arg_neg_eq_arg_add_pi_of_im_neg h]
  push_cast
  ring

/-- Horizontal side away from the real axis. -/
theorem horizontal {a b c : ℝ} (hc : c ≠ 0) :
    ∫ x in a..b, 1 / ((x : ℂ) + c * I) = log (b + c * I) - log (a + c * I) := by
  have hne : ∀ x : ℝ, (x : ℂ) + c * I ≠ 0 := fun x h => hc (by
    have := congrArg Complex.im h; simpa using this)
  have hs : ∀ x : ℝ, (x : ℂ) + c * I ∈ slitPlane := fun x => by
    rw [mem_slitPlane_iff]; right; simpa using hc
  apply integral_eq_sub_of_hasDerivAt
  · intro x _
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) + c * I) 1 x :=
      (hasDerivAt_id x).ofReal_comp.add_const _
    simpa using h1.clog_real (hs x)
  · apply ContinuousOn.intervalIntegrable
    exact (continuous_const.div (by fun_prop) hne).continuousOn

/-- Vertical side in the right half-plane. -/
theorem vertical_right {b c d : ℝ} (hb : 0 < b) :
    ∫ y in c..d, 1 / ((b : ℂ) + y * I) = -I * (log (b + d * I) - log (b + c * I)) := by
  have hne : ∀ y : ℝ, (b : ℂ) + y * I ≠ 0 := fun y h => by
    have := congrArg Complex.re h; simp at this; linarith
  have hs : ∀ y : ℝ, (b : ℂ) + y * I ∈ slitPlane := fun y => by
    rw [mem_slitPlane_iff]; left; simpa using hb
  rw [mul_sub]
  apply integral_eq_sub_of_hasDerivAt (f := fun y : ℝ => -I * log ((b : ℂ) + y * I))
  · intro y _
    have h1 : HasDerivAt (fun t : ℝ => (b : ℂ) + t * I) I y := by
      simpa using ((hasDerivAt_id y).ofReal_comp.mul_const I).const_add (b : ℂ)
    have h2 := (h1.clog_real (hs y)).const_mul (-I)
    convert h2 using 1
    field_simp [hne y]
    ring_nf
    simp [Complex.I_sq]
  · apply ContinuousOn.intervalIntegrable
    exact (continuous_const.div (by fun_prop) hne).continuousOn

/-- Vertical side in the left half-plane, using the branch log(-u). -/
theorem vertical_left {a c d : ℝ} (ha : a < 0) :
    ∫ y in c..d, 1 / ((a : ℂ) + y * I) =
      -I * (log (-((a : ℂ) + d * I)) - log (-((a : ℂ) + c * I))) := by
  have hne : ∀ y : ℝ, (a : ℂ) + y * I ≠ 0 := fun y h => by
    have := congrArg Complex.re h; simp at this; linarith
  have hs : ∀ y : ℝ, -((a : ℂ) + y * I) ∈ slitPlane := fun y => by
    rw [mem_slitPlane_iff]; left; simp; linarith
  rw [mul_sub]
  apply integral_eq_sub_of_hasDerivAt (f := fun y : ℝ => -I * log (-((a : ℂ) + y * I)))
  · intro y _
    have h1 : HasDerivAt (fun t : ℝ => -((a : ℂ) + t * I)) (-I) y := by
      have h0 := (((hasDerivAt_id y).ofReal_comp.mul_const I).const_add (a : ℂ)).neg
      convert h0 using 1
      · funext x
        simp only [Pi.neg_apply, id]
      · simp
    have h2 := (h1.clog_real (hs y)).const_mul (-I)
    convert h2 using 1
    field_simp [hne y]
    ring_nf
    simp [Complex.I_sq]
  · apply ContinuousOn.intervalIntegrable
    exact (continuous_const.div (by fun_prop) hne).continuousOn

/-- The winding integral of a rectangle around the origin. -/
theorem rect_inv {a b c d : ℝ} (ha : a < 0) (hb : 0 < b) (hc : c < 0) (hd : 0 < d) :
    (∫ x in a..b, 1 / ((x : ℂ) + c * I)) - (∫ x in a..b, 1 / ((x : ℂ) + d * I)) +
      I • (∫ y in c..d, 1 / ((b : ℂ) + y * I)) - I • (∫ y in c..d, 1 / ((a : ℂ) + y * I)) =
    2 * Real.pi * I := by
  rw [horizontal hc.ne, horizontal hd.ne', vertical_right hb, vertical_left ha]
  have e1 : log (-((a : ℂ) + d * I)) = log ((a : ℂ) + d * I) - Real.pi * I :=
    log_neg_of_im_pos (by simpa using hd)
  have e2 : log (-((a : ℂ) + c * I)) = log ((a : ℂ) + c * I) + Real.pi * I :=
    log_neg_of_im_neg (by simpa using hc)
  rw [e1, e2]
  simp only [smul_eq_mul]
  linear_combination (log ((b : ℂ) + c * I) - log ((b : ℂ) + d * I) + log ((a : ℂ) + d * I) -
    log ((a : ℂ) + c * I) - 2 * (Real.pi : ℂ) * I) * Complex.I_sq

/-- Cauchy's integral formula for a rectangle, in Mathlib's boundary form. -/
theorem rect_cauchy {f : ℂ → ℂ} {z w s : ℂ} (h1 : z.re < s.re) (h2 : s.re < w.re)
    (h3 : z.im < s.im) (h4 : s.im < w.im)
    (hf : DifferentiableOn ℂ f ([[z.re, w.re]] ×ℂ [[z.im, w.im]])) :
    (∫ x : ℝ in z.re..w.re, f (x + z.im * I) / (x + z.im * I - s)) -
      (∫ x : ℝ in z.re..w.re, f (x + w.im * I) / (x + w.im * I - s)) +
      I • (∫ y : ℝ in z.im..w.im, f (re w + y * I) / (re w + y * I - s)) -
      I • (∫ y : ℝ in z.im..w.im, f (re z + y * I) / (re z + y * I - s)) =
    2 * Real.pi * I * f s := by
  set R := [[z.re, w.re]] ×ℂ [[z.im, w.im]] with hR
  have hO : Ioo z.re w.re ×ℂ Ioo z.im w.im ⊆ R := by
    intro u hu
    rw [hR, Complex.mem_reProdIm, uIcc_of_le (by linarith : z.re ≤ w.re),
      uIcc_of_le (by linarith : z.im ≤ w.im)]
    rw [Complex.mem_reProdIm] at hu
    exact ⟨Ioo_subset_Icc_self hu.1, Ioo_subset_Icc_self hu.2⟩
  have hOo : IsOpen (Ioo z.re w.re ×ℂ Ioo z.im w.im) := isOpen_Ioo.reProdIm isOpen_Ioo
  have hsO : s ∈ Ioo z.re w.re ×ℂ Ioo z.im w.im := ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
  have hRs : R ∈ nhds s := Filter.mem_of_superset (hOo.mem_nhds hsO) hO
  have hfs : DifferentiableAt ℂ f s := hf.differentiableAt hRs
  set g := dslope f s
  have hgc : ContinuousOn g R := (continuousOn_dslope hRs).2 ⟨hf.continuousOn, hfs⟩
  have hgd : ∀ x ∈ Ioo (min z.re w.re) (max z.re w.re) ×ℂ Ioo (min z.im w.im) (max z.im w.im) \ {s},
      DifferentiableAt ℂ g x := by
    intro x hx
    have hxs : x ≠ s := hx.2
    have hxO : x ∈ Ioo z.re w.re ×ℂ Ioo z.im w.im := by
      have := hx.1
      rwa [min_eq_left (by linarith : z.re ≤ w.re), max_eq_right (by linarith : z.re ≤ w.re),
        min_eq_left (by linarith : z.im ≤ w.im), max_eq_right (by linarith : z.im ≤ w.im)] at this
    have hfx : DifferentiableAt ℂ f x := hf.differentiableAt
      (Filter.mem_of_superset (hOo.mem_nhds hxO) hO)
    exact (differentiableAt_dslope_of_ne hxs).2 hfx
  have hG := integral_boundary_rect_eq_zero_of_differentiable_on_off_countable g z w {s}
    (Set.countable_singleton s) hgc hgd
  -- split the integrand on the boundary
  have hsplit : ∀ u : ℂ, u ≠ s → f u / (u - s) = g u + f s * (1 / (u - s)) := by
    intro u hu
    have hus : u - s ≠ 0 := sub_ne_zero.mpr hu
    simp only [g, dslope_of_ne _ hu, slope_def_field]
    field_simp
    ring
  have hb1 : ∀ x : ℝ, (x : ℂ) + z.im * I ≠ s := fun x h => by
    have := congrArg Complex.im h; simp at this; linarith
  have hb2 : ∀ x : ℝ, (x : ℂ) + w.im * I ≠ s := fun x h => by
    have := congrArg Complex.im h; simp at this; linarith
  have hb3 : ∀ y : ℝ, (re w : ℂ) + y * I ≠ s := fun y h => by
    have := congrArg Complex.re h; simp at this; linarith
  have hb4 : ∀ y : ℝ, (re z : ℂ) + y * I ≠ s := fun y h => by
    have := congrArg Complex.re h; simp at this; linarith
  -- continuity of the pieces on the sides
  have hmemH : ∀ (c : ℝ), c ∈ [[z.im, w.im]] → ∀ x ∈ [[z.re, w.re]], (x : ℂ) + c * I ∈ R :=
    fun c hc x hx => ⟨by simpa using hx, by simpa using hc⟩
  have hmemV : ∀ (c : ℝ), c ∈ [[z.re, w.re]] → ∀ y ∈ [[z.im, w.im]], (c : ℂ) + y * I ∈ R :=
    fun c hc y hy => ⟨by simpa using hc, by simpa using hy⟩
  have hzi : z.im ∈ [[z.im, w.im]] := left_mem_uIcc
  have hwi : w.im ∈ [[z.im, w.im]] := right_mem_uIcc
  have hzr : z.re ∈ [[z.re, w.re]] := left_mem_uIcc
  have hwr : w.re ∈ [[z.re, w.re]] := right_mem_uIcc
  have gH : ∀ c ∈ [[z.im, w.im]], IntervalIntegrable (fun x : ℝ => g (x + c * I)) volume z.re w.re :=
    fun c hc => (hgc.comp (by fun_prop : Continuous fun x : ℝ => (x : ℂ) + c * I).continuousOn
      (fun x hx => hmemH c hc x hx)).intervalIntegrable
  have gV : ∀ c ∈ [[z.re, w.re]], IntervalIntegrable (fun y : ℝ => g (c + y * I)) volume z.im w.im :=
    fun c hc => (hgc.comp (by fun_prop : Continuous fun y : ℝ => (c : ℂ) + y * I).continuousOn
      (fun y hy => hmemV c hc y hy)).intervalIntegrable
  have kH : ∀ c : ℝ, (∀ x : ℝ, (x : ℂ) + c * I ≠ s) →
      IntervalIntegrable (fun x : ℝ => f s * (1 / ((x : ℂ) + c * I - s))) volume z.re w.re :=
    fun c hc => (continuous_const.mul (continuous_const.div (by fun_prop)
      fun x => sub_ne_zero.mpr (hc x))).intervalIntegrable _ _
  have kV : ∀ c : ℝ, (∀ y : ℝ, (c : ℂ) + y * I ≠ s) →
      IntervalIntegrable (fun y : ℝ => f s * (1 / ((c : ℂ) + y * I - s))) volume z.im w.im :=
    fun c hc => (continuous_const.mul (continuous_const.div (by fun_prop)
      fun y => sub_ne_zero.mpr (hc y))).intervalIntegrable _ _
  have e1 : (∫ x : ℝ in z.re..w.re, f (x + z.im * I) / (x + z.im * I - s)) =
      (∫ x : ℝ in z.re..w.re, g (x + z.im * I)) +
        f s * ∫ x : ℝ in z.re..w.re, 1 / ((x : ℂ) + z.im * I - s) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add (gH _ hzi) (kH _ hb1)]
    exact intervalIntegral.integral_congr fun x _ => hsplit _ (hb1 x)
  have e2 : (∫ x : ℝ in z.re..w.re, f (x + w.im * I) / (x + w.im * I - s)) =
      (∫ x : ℝ in z.re..w.re, g (x + w.im * I)) +
        f s * ∫ x : ℝ in z.re..w.re, 1 / ((x : ℂ) + w.im * I - s) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add (gH _ hwi) (kH _ hb2)]
    exact intervalIntegral.integral_congr fun x _ => hsplit _ (hb2 x)
  have e3 : (∫ y : ℝ in z.im..w.im, f (re w + y * I) / (re w + y * I - s)) =
      (∫ y : ℝ in z.im..w.im, g (re w + y * I)) +
        f s * ∫ y : ℝ in z.im..w.im, 1 / ((re w : ℂ) + y * I - s) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add (gV _ hwr) (kV _ hb3)]
    exact intervalIntegral.integral_congr fun y _ => hsplit _ (hb3 y)
  have e4 : (∫ y : ℝ in z.im..w.im, f (re z + y * I) / (re z + y * I - s)) =
      (∫ y : ℝ in z.im..w.im, g (re z + y * I)) +
        f s * ∫ y : ℝ in z.im..w.im, 1 / ((re z : ℂ) + y * I - s) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add (gV _ hzr) (kV _ hb4)]
    exact intervalIntegral.integral_congr fun y _ => hsplit _ (hb4 y)
  -- the winding integral after translating s to the origin
  have hsd : s = (s.re : ℂ) + s.im * I := (re_add_im s).symm
  have t1 : ∀ c : ℝ, (∫ x : ℝ in z.re..w.re, 1 / ((x : ℂ) + c * I - s)) =
      ∫ x : ℝ in (z.re - s.re)..(w.re - s.re), 1 / ((x : ℂ) + (c - s.im) * I) := by
    intro c
    rw [← intervalIntegral.integral_comp_sub_right]
    refine intervalIntegral.integral_congr fun x _ => ?_
    congr 1
    conv_lhs => rw [hsd]
    push_cast
    ring
  have t2 : ∀ c : ℝ, (∫ y : ℝ in z.im..w.im, 1 / ((c : ℂ) + y * I - s)) =
      ∫ y : ℝ in (z.im - s.im)..(w.im - s.im), 1 / (((c - s.re : ℝ) : ℂ) + y * I) := by
    intro c
    rw [← intervalIntegral.integral_comp_sub_right]
    refine intervalIntegral.integral_congr fun y _ => ?_
    congr 1
    conv_lhs => rw [hsd]
    push_cast
    ring
  have hW := rect_inv (a := z.re - s.re) (b := w.re - s.re) (c := z.im - s.im) (d := w.im - s.im)
    (by linarith) (by linarith) (by linarith) (by linarith)
  rw [e1, e2, e3, e4, t1, t1, t2, t2]
  push_cast at hW ⊢
  have hG' := hG
  simp only [smul_eq_mul] at hG' hW ⊢
  linear_combination hG' + f s * hW

/-- The vertical-side bound used for an interval integral of a nonnegative integrable function. -/
theorem interval_le_integral {g : ℝ → ℝ} (hg : Integrable g) (h0 : ∀ y, 0 ≤ g y) {T : ℝ}
    (hT : 0 ≤ T) : ∫ y in (-T)..T, g y ≤ ∫ y, g y := by
  rw [intervalIntegral.integral_of_le (by linarith)]
  exact setIntegral_le_integral hg (Filter.Eventually.of_forall h0)

/-- Cauchy's estimate on the strip 0 ≤ Re w ≤ 1/2 for a function with Gaussian decay: the value
at an interior real point is controlled by the L¹ norms on the two edges. -/
theorem strip_cauchy {F : ℂ → ℂ} (hF : Differentiable ℂ F) {M s : ℝ} (hs : 0 < s)
    (hs' : s < 1/2)
    (hM : ∀ x y : ℝ, 0 ≤ x → x ≤ 1/2 → ‖F (x + y * I)‖ ≤ M * Real.exp (-y^2))
    (hi0 : Integrable (fun y : ℝ => ‖F (y * I)‖))
    (hi1 : Integrable (fun y : ℝ => ‖F ((1/2 : ℝ) + y * I)‖)) :
    2 * Real.pi * ‖F s‖ ≤ (1/s) * (∫ y : ℝ, ‖F (y * I)‖) +
      (1/(1/2 - s)) * ∫ y : ℝ, ‖F ((1/2 : ℝ) + y * I)‖ := by
  have hM0 : 0 ≤ M := by
    have := hM 0 0 le_rfl (by norm_num)
    simp at this
    exact (norm_nonneg _).trans this
  set Lt := (1/s) * (∫ y : ℝ, ‖F (y * I)‖) + (1/(1/2 - s)) * ∫ y : ℝ, ‖F ((1/2 : ℝ) + y * I)‖
  have key : ∀ T : ℝ, 1 ≤ T → 2 * Real.pi * ‖F s‖ ≤ Lt + M / T := by
    intro T hT
    have hT0 : 0 < T := by linarith
    have hc : (∫ x : ℝ in (0:ℝ)..(1/2), F (x + (-T) * I) / (x + (-T) * I - s)) -
        (∫ x : ℝ in (0:ℝ)..(1/2), F (x + T * I) / (x + T * I - s)) +
        I • (∫ y : ℝ in (-T)..T, F ((1/2 : ℝ) + y * I) / ((1/2 : ℝ) + y * I - s)) -
        I • (∫ y : ℝ in (-T)..T, F ((0:ℝ) + y * I) / ((0:ℝ) + y * I - s)) =
        2 * Real.pi * I * F s := by
      have h := rect_cauchy (f := F) (z := ⟨0, -T⟩) (w := ⟨1/2, T⟩) (s := (s : ℂ))
        (by simpa using hs) (by simpa using hs') (by simp; linarith) (by simp; linarith)
        hF.differentiableOn
      simpa using h
    -- bounds on the four sides
    have hb : ‖∫ x : ℝ in (0:ℝ)..(1/2), F (x + (-T) * I) / (x + (-T) * I - s)‖ ≤
        M * Real.exp (-T^2) / T * |1/2 - 0| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro x hx
      rw [uIoc_of_le (by norm_num)] at hx
      have hn : T ≤ ‖(x : ℂ) + (-T) * I - s‖ := by
        have h := Complex.abs_im_le_norm ((x : ℂ) + (-T) * I - s)
        have him : ((x : ℂ) + (-T) * I - s).im = -T := by simp
        rw [him, abs_neg, abs_of_pos hT0] at h
        exact h
      rw [norm_div]
      have h1 := hM x (-T) hx.1.le hx.2
      rw [neg_sq] at h1
      push_cast at h1
      exact div_le_div₀ (by positivity) h1 hT0 hn
    have ht : ‖∫ x : ℝ in (0:ℝ)..(1/2), F (x + T * I) / (x + T * I - s)‖ ≤
        M * Real.exp (-T^2) / T * |1/2 - 0| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro x hx
      rw [uIoc_of_le (by norm_num)] at hx
      have hn : T ≤ ‖(x : ℂ) + T * I - s‖ := by
        have h := Complex.abs_im_le_norm ((x : ℂ) + T * I - s)
        have him : ((x : ℂ) + T * I - s).im = T := by simp
        rw [him, abs_of_pos hT0] at h
        exact h
      rw [norm_div]
      exact div_le_div₀ (by positivity) (hM x T hx.1.le hx.2) hT0 hn
    have hr : ‖I • ∫ y : ℝ in (-T)..T, F ((1/2 : ℝ) + y * I) / ((1/2 : ℝ) + y * I - s)‖ ≤
        (1/(1/2 - s)) * ∫ y : ℝ, ‖F ((1/2 : ℝ) + y * I)‖ := by
      rw [norm_smul, Complex.norm_I, one_mul]
      refine (intervalIntegral.norm_integral_le_integral_norm (by linarith)).trans ?_
      have hp : ∀ y : ℝ, ‖F ((1/2 : ℝ) + y * I) / ((1/2 : ℝ) + y * I - s)‖ ≤
          (1/(1/2 - s)) * ‖F ((1/2 : ℝ) + y * I)‖ := by
        intro y
        have hn : 1/2 - s ≤ ‖((1/2 : ℝ) : ℂ) + y * I - s‖ := by
          have h := Complex.abs_re_le_norm (((1/2 : ℝ) : ℂ) + y * I - s)
          have hre : (((1/2 : ℝ) : ℂ) + y * I - s).re = 1/2 - s := by simp
          rw [hre, abs_of_pos (by linarith)] at h
          exact h
        rw [norm_div]
        calc ‖F ((1/2 : ℝ) + y * I)‖ / ‖((1/2 : ℝ) : ℂ) + y * I - s‖
            ≤ ‖F ((1/2 : ℝ) + y * I)‖ / (1/2 - s) :=
              div_le_div_of_nonneg_left (norm_nonneg _) (by linarith) hn
          _ = (1/(1/2 - s)) * ‖F ((1/2 : ℝ) + y * I)‖ := by ring
      calc ∫ y in (-T)..T, ‖F ((1/2 : ℝ) + y * I) / ((1/2 : ℝ) + y * I - s)‖
          ≤ ∫ y in (-T)..T, (1/(1/2 - s)) * ‖F ((1/2 : ℝ) + y * I)‖ :=
            intervalIntegral.integral_mono_on (by linarith)
              (Continuous.intervalIntegrable (by
                refine Continuous.norm (Continuous.div (hF.continuous.comp (by fun_prop))
                  (by fun_prop) fun y => ?_)
                intro h; have := congrArg Complex.re h; simp at this; linarith) _ _)
              ((hi1.const_mul _).intervalIntegrable) fun y _ => hp y
        _ ≤ ∫ y : ℝ, (1/(1/2 - s)) * ‖F ((1/2 : ℝ) + y * I)‖ :=
            interval_le_integral (hi1.const_mul (1/(1/2 - s)))
              (fun y => mul_nonneg (le_of_lt (one_div_pos.mpr (by linarith))) (norm_nonneg _))
              hT0.le
        _ = (1/(1/2 - s)) * ∫ y : ℝ, ‖F ((1/2 : ℝ) + y * I)‖ := integral_const_mul _ _
    have hl : ‖I • ∫ y : ℝ in (-T)..T, F ((0:ℝ) + y * I) / ((0:ℝ) + y * I - s)‖ ≤
        (1/s) * ∫ y : ℝ, ‖F (y * I)‖ := by
      rw [norm_smul, Complex.norm_I, one_mul]
      refine (intervalIntegral.norm_integral_le_integral_norm (by linarith)).trans ?_
      have hp : ∀ y : ℝ, ‖F ((0:ℝ) + y * I) / ((0:ℝ) + y * I - s)‖ ≤ (1/s) * ‖F (y * I)‖ := by
        intro y
        have hn : s ≤ ‖((0:ℝ) : ℂ) + y * I - s‖ := by
          have h := Complex.abs_re_le_norm (((0:ℝ) : ℂ) + y * I - s)
          have hre : (((0:ℝ) : ℂ) + y * I - s).re = -s := by simp
          rw [hre, abs_neg, abs_of_pos hs] at h
          exact h
        have hF0 : F ((0:ℝ) + y * I) = F (y * I) := by simp
        rw [norm_div, hF0]
        calc ‖F (y * I)‖ / ‖((0:ℝ) : ℂ) + y * I - s‖ ≤ ‖F (y * I)‖ / s :=
              div_le_div_of_nonneg_left (norm_nonneg _) hs hn
          _ = (1/s) * ‖F (y * I)‖ := by ring
      calc ∫ y in (-T)..T, ‖F ((0:ℝ) + y * I) / ((0:ℝ) + y * I - s)‖
          ≤ ∫ y in (-T)..T, (1/s) * ‖F (y * I)‖ :=
            intervalIntegral.integral_mono_on (by linarith)
              (Continuous.intervalIntegrable (by
                refine Continuous.norm (Continuous.div (hF.continuous.comp (by fun_prop))
                  (by fun_prop) fun y => ?_)
                intro h; have := congrArg Complex.re h; simp at this; linarith) _ _)
              ((hi0.const_mul _).intervalIntegrable) fun y _ => hp y
        _ ≤ ∫ y : ℝ, (1/s) * ‖F (y * I)‖ :=
            interval_le_integral (hi0.const_mul (1/s))
              (fun y => mul_nonneg (le_of_lt (one_div_pos.mpr hs)) (norm_nonneg _)) hT0.le
        _ = (1/s) * ∫ y : ℝ, ‖F (y * I)‖ := integral_const_mul _ _
    have hn : ‖(2 * Real.pi * I * F s : ℂ)‖ = 2 * Real.pi * ‖F s‖ := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I]
      simp [abs_of_pos Real.pi_pos]
    have hsum : 2 * Real.pi * ‖F s‖ ≤
        ‖∫ x : ℝ in (0:ℝ)..(1/2), F (x + (-T) * I) / (x + (-T) * I - s)‖ +
        ‖∫ x : ℝ in (0:ℝ)..(1/2), F (x + T * I) / (x + T * I - s)‖ +
        ‖I • ∫ y : ℝ in (-T)..T, F ((1/2 : ℝ) + y * I) / ((1/2 : ℝ) + y * I - s)‖ +
        ‖I • ∫ y : ℝ in (-T)..T, F ((0:ℝ) + y * I) / ((0:ℝ) + y * I - s)‖ := by
      rw [← hn, ← hc]
      refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
      refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
      exact norm_sub_le _ _
    have he : Real.exp (-T^2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hb' : M * Real.exp (-T^2) / T * |1/2 - 0| ≤ M / T / 2 := by
      rw [show |(1:ℝ)/2 - 0| = 1/2 by norm_num]
      have : M * Real.exp (-T^2) ≤ M := by nlinarith
      have h2 : M * Real.exp (-T^2) / T ≤ M / T := div_le_div_of_nonneg_right this hT0.le
      linarith
    simp only [Lt]
    linarith [hb.trans hb', ht.trans hb', hr, hl]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hT : 1 ≤ max 1 (M / ε) := le_max_left _ _
  have h := key _ hT
  have hMT : M / max 1 (M / ε) ≤ ε := by
    rw [div_le_iff₀ (by linarith)]
    have := le_max_right 1 (M / ε)
    rw [div_le_iff₀ hε] at this
    nlinarith
  linarith

end Barrier.Rect
