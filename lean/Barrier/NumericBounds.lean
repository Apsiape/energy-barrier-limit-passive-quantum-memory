import Barrier.NumericKey

/-! The numerical input of Theorem A, second part: polynomial bounds in H = 2 + n for the
width, exponent and radius of the record estimate, and the bound keyG n ≤ K · scale n for all
n ≥ 1, with K depending only on the micro and the chosen constants. -/

noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
open TwoD TwoD.B
namespace Barrier.Numerics
set_option linter.unusedSectionVars false

open Production Grid Grid.Layout Shell Shell.Plane Schatten Thermal.Band.PlanarScale

theorem logH_le {H : ℝ} (hH : 0 < H) : Real.log H ≤ H := by
  linarith [Real.log_le_sub_one_of_pos hH]

theorem one_le_logH {n : ℕ} (hn : 1 ≤ n) : 1 ≤ Real.log (2 + n) := by
  have h3 : (3 : ℝ) ≤ 2 + n := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have he : Real.exp 1 ≤ 3 := by
    have := Real.exp_one_lt_d9
    linarith
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log (2 + n) := Real.log_le_log (Real.exp_pos _) (he.trans h3)

theorem width_le {c : ℝ} (hc : 0 ≤ c) {H : ℝ} (hH : 1 ≤ H) :
    (width c H : ℝ) ≤ (c + 1) * H := by
  have h1 := Nat.ceil_lt_add_one (show 0 ≤ c * Real.log H from
    mul_nonneg hc (Real.log_nonneg hH))
  have h2 := logH_le (by linarith : 0 < H)
  unfold width
  nlinarith

theorem width_le_log {c : ℝ} (hc : 0 ≤ c) {n : ℕ} (hn : 1 ≤ n) :
    (width c (2 + n) : ℝ) ≤ (c + 1) * Real.log (2 + n) := by
  have h1 := Nat.ceil_lt_add_one (show 0 ≤ c * Real.log (2 + n) from
    mul_nonneg hc (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])))
  have := one_le_logH hn
  unfold width
  nlinarith

theorem multiple_le (μ : Micro) {C : ℝ} (hC : 0 ≤ C) (W : ℕ) :
    (multiple μ C W : ℝ) ≤ C * (1 + (W : ℝ)) ^ μ.D / 2 + 1 :=
  (Nat.ceil_lt_add_one (by positivity)).le

/-- The exponent is O(log^D). -/
theorem exponent_le (μ : Micro) {C c : ℝ} (hC : 0 ≤ C) (hc : 0 ≤ c) {n : ℕ} (hn : 1 ≤ n) :
    exponent μ C c (2 + n) ≤ (C * (c + 2) ^ μ.D + 2) * Real.log (2 + n) ^ μ.D := by
  have hl := one_le_logH hn
  have hw := width_le_log hc hn
  have hm := multiple_le μ hC (width c (2 + n))
  have h1 : 1 + (width c (2 + n) : ℝ) ≤ (c + 2) * Real.log (2 + n) := by nlinarith
  have h2 : (1 + (width c (2 + n) : ℝ)) ^ μ.D ≤ ((c + 2) * Real.log (2 + n)) ^ μ.D :=
    pow_le_pow_left₀ (by positivity) h1 _
  have h3 : (1 : ℝ) ≤ Real.log (2 + n) ^ μ.D := one_le_pow₀ hl
  unfold exponent
  rw [mul_pow] at h2
  nlinarith [mul_le_mul_of_nonneg_left h2 hC]

/-- The radius is polynomial in H = 2 + n. -/
theorem radius_le (μ : Micro) {C c : ℝ} (hC : 0 ≤ C) (hc : 0 ≤ c) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ n : ℕ, (Static.radius μ C c (2 + n) : ℝ) ≤ K * (2 + (n : ℝ)) ^ (μ.D + 3) := by
  set Kw := c + 1
  set Kk := C * (c + 2) ^ μ.D / 2 + 1
  set Ks := ((μ.D : ℝ) + 1) * 2 * Kk + 1
  set Kspan := Ks * (100 * Kw)
  have hdf := depthFactor_pos
  refine ⟨max 1 (max (reachFactor * Kw) ((depthFactor + 18) * Kspan)), le_max_left _ _, fun n => ?_⟩
  set H : ℝ := 2 + n with hHdef
  have hH1 : 1 ≤ H := by have := Nat.cast_nonneg (α := ℝ) n; linarith
  have hH0 : 0 < H := by linarith
  have hlog := logH_le hH0
  have hlog0 : 0 ≤ Real.log H := Real.log_nonneg hH1
  have hW := width_le hc hH1
  have hW1 : 1 + (width c H : ℝ) ≤ (c + 2) * H := by nlinarith
  have hk : (multiple μ C (width c H) : ℝ) ≤ Kk * H ^ μ.D := by
    have h1 := multiple_le μ hC (width c H)
    have h2 : (1 + (width c H : ℝ)) ^ μ.D ≤ ((c + 2) * H) ^ μ.D :=
      pow_le_pow_left₀ (by positivity) hW1 _
    rw [mul_pow] at h2
    have h3 : (1 : ℝ) ≤ H ^ μ.D := one_le_pow₀ hH1
    have : C * (1 + (width c H : ℝ)) ^ μ.D / 2 ≤ C * (c + 2) ^ μ.D / 2 * H ^ μ.D := by
      nlinarith [mul_le_mul_of_nonneg_left h2 hC]
    simp only [Kk]
    nlinarith
  have hHD : (1 : ℝ) ≤ H ^ μ.D := one_le_pow₀ hH1
  have hpow : ∀ a b : ℕ, a ≤ b → H ^ a ≤ H ^ b := fun a b h => pow_le_pow_right₀ hH1 h
  have hmax1 : reachFactor * Kw ≤ max 1 (max (reachFactor * Kw) ((depthFactor + 18) * Kspan)) :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hmax2 : (depthFactor + 18) * Kspan ≤
      max 1 (max (reachFactor * Kw) ((depthFactor + 18) * Kspan)) :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hreach : 0 < reachFactor := by unfold reachFactor; linarith
  have hKk : 0 ≤ Kk := by positivity
  unfold Static.radius
  split_ifs with hD
  · -- the plane: the test width
    unfold testWidth
    have h1 : (⌊reachFactor * (width c H : ℝ) * Real.log H⌋₊ : ℝ) ≤
        reachFactor * (width c H : ℝ) * Real.log H :=
      Nat.floor_le (by positivity)
    have h2 : reachFactor * (width c H : ℝ) * Real.log H ≤ reachFactor * Kw * H ^ 2 := by
      have := mul_le_mul hW hlog hlog0 (by positivity)
      calc reachFactor * (width c H : ℝ) * Real.log H =
            reachFactor * ((width c H : ℝ) * Real.log H) := by ring
        _ ≤ reachFactor * ((c + 1) * H * H) := by gcongr
        _ = reachFactor * Kw * H ^ 2 := by ring
    have h3 : H ^ 2 ≤ H ^ (μ.D + 3) := hpow 2 (μ.D + 3) (by omega)
    calc _ ≤ reachFactor * Kw * H ^ 2 := h1.trans h2
      _ ≤ max 1 (max (reachFactor * Kw) ((depthFactor + 18) * Kspan)) * H ^ (μ.D + 3) :=
          mul_le_mul hmax1 h3 (by positivity) (by positivity)
  · -- higher dimensions: the outer radius of the resolution
    unfold Resolution.outer Resolution.span Resolution.steps
    set k := multiple μ C (width c H)
    have hs1 : (⌈((μ.D : ℝ) + 1) * (2 * (k : ℝ)) * Real.log H⌉₊ : ℝ) ≤ Ks * H ^ (μ.D + 1) := by
      have h1 := (Nat.ceil_lt_add_one (show 0 ≤ ((μ.D : ℝ) + 1) * (2 * (k : ℝ)) * Real.log H by
        positivity)).le
      have h2 : ((μ.D : ℝ) + 1) * (2 * (k : ℝ)) * Real.log H ≤
          ((μ.D : ℝ) + 1) * 2 * Kk * H ^ (μ.D + 1) := by
        have := mul_le_mul hk hlog hlog0 (by positivity)
        calc ((μ.D : ℝ) + 1) * (2 * (k : ℝ)) * Real.log H =
              ((μ.D : ℝ) + 1) * 2 * ((k : ℝ) * Real.log H) := by ring
          _ ≤ ((μ.D : ℝ) + 1) * 2 * (Kk * H ^ μ.D * H) := by gcongr
          _ = _ := by ring
      have h3 : (1 : ℝ) ≤ H ^ (μ.D + 1) := one_le_pow₀ hH1
      simp only [Ks]
      nlinarith
    have hspan : ((⌈((μ.D : ℝ) + 1) * (2 * (k : ℝ)) * Real.log H⌉₊ *
        (100 * width c H) : ℕ) : ℝ) ≤ Kspan * H ^ (μ.D + 2) := by
      push_cast
      have h100 : 100 * (width c H : ℝ) ≤ 100 * Kw * H := by
        have := hW
        simp only [Kw]
        linarith
      calc (⌈((μ.D : ℝ) + 1) * (2 * (k : ℝ)) * Real.log H⌉₊ : ℝ) * (100 * (width c H : ℝ))
          ≤ (Ks * H ^ (μ.D + 1)) * (100 * Kw * H) := mul_le_mul hs1 h100 (by positivity)
            (by positivity)
        _ = Kspan * H ^ (μ.D + 2) := by simp only [Kspan]; ring
    have h1 := Nat.floor_le (show 0 ≤ (depthFactor + 18) *
        ((⌈((μ.D : ℝ) + 1) * (2 * (k : ℝ)) * Real.log H⌉₊ * (100 * width c H) : ℕ) : ℝ) *
          Real.log H by positivity)
    calc _ ≤ (depthFactor + 18) *
          ((⌈((μ.D : ℝ) + 1) * (2 * (k : ℝ)) * Real.log H⌉₊ * (100 * width c H) : ℕ) : ℝ) *
            Real.log H := h1
      _ ≤ (depthFactor + 18) * (Kspan * H ^ (μ.D + 2)) * H := by gcongr
      _ = (depthFactor + 18) * Kspan * H ^ (μ.D + 3) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hmax2 (by positivity)

end Barrier.Numerics
