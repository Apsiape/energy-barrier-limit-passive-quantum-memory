import Barrier.NumericBounds

/-! The threshold keyG is dominated by the scale: keyG n ≤ K · scale n for all n ≥ 1. -/

noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
open TwoD TwoD.B
namespace Barrier.Numerics
set_option linter.unusedSectionVars false

open Production Grid Grid.Layout Shell Shell.Plane Schatten

theorem largest_le (μ : Micro) (n : ℕ) :
    largest μ n ≤ (1 + 24 ^ μ.D * (μ.occupancy : ℝ) * μ.dim) * (2 + (n : ℝ)) ^ μ.D := by
  have hH : (1 : ℝ) ≤ 2 + n := by have := Nat.cast_nonneg (α := ℝ) n; linarith
  have h1 : (1 : ℝ) ≤ (2 + (n : ℝ)) ^ μ.D := one_le_pow₀ hH
  have h2 : ((4 * (5 * (2 + n) + 1) : ℕ) : ℝ) ≤ 24 * (2 + (n : ℝ)) := by push_cast; linarith
  have h3 : ((4 * (5 * (2 + n) + 1) : ℕ) : ℝ) ^ μ.D ≤ 24 ^ μ.D * (2 + (n : ℝ)) ^ μ.D := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) h2 _
  unfold largest size siteVolume
  push_cast
  push_cast at h3
  have h4 : 0 ≤ (μ.occupancy : ℝ) * μ.dim := by positivity
  nlinarith [mul_le_mul_of_nonneg_right h3 h4]

theorem log_le_poly {x A : ℝ} (hx : 0 < x) (hA : 1 ≤ A) {H : ℝ} (hH : 1 ≤ H) {e : ℕ}
    (h : x ≤ A * H ^ e) : Real.log x ≤ Real.log A + e * Real.log H := by
  have hA0 : 0 < A := by linarith
  calc Real.log x ≤ Real.log (A * H ^ e) := Real.log_le_log hx h
    _ = Real.log A + e * Real.log H := by
        rw [Real.log_mul hA0.ne' (by positivity), Real.log_pow]

set_option maxHeartbeats 1000000 in
/-- The logarithm of the polynomial part is O(log(2+n)). -/
theorem logPoly_le (μ : Micro) {C₀ c₀ C₁ : ℝ} (hC₀ : 0 < C₀) (hc₀ : 0 ≤ c₀) (hC₁ : 0 < C₁) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, 1 ≤ n →
      Real.log (piPoly μ C₀ c₀ C₁ n) ≤ K * Real.log (2 + n) := by
  obtain ⟨Kr, hKr, hr⟩ := radius_le μ hC₀.le hc₀
  set Kl := 1 + 24 ^ μ.D * (μ.occupancy : ℝ) * μ.dim
  set Kp := C₀ * (c₀ + 2) ^ μ.D + 2
  set B := Static.bound μ C₀ c₀
  set pw := Static.power μ C₀ c₀
  have hKl : 1 ≤ Kl := by simp only [Kl]; have : 0 ≤ 24 ^ μ.D * (μ.occupancy : ℝ) * μ.dim := by positivity
                          linarith
  have hKp : 1 ≤ Kp := by simp only [Kp]; have : 0 ≤ C₀ * (c₀ + 2) ^ μ.D := by positivity
                          linarith
  have hB := Static.bound_pos μ C₀ c₀
  set c0 := |Real.log (2 * meanCoeff)| + Real.log Kl + 4/9 * |Real.log B| +
    1/72 * (μ.D * Real.log (8 * Kr) + |Real.log C₁| + 2 * Real.log Kp)
  set c1 := (μ.D : ℝ) + 4/9 * |pw| + 1/72 * ((μ.D : ℝ) * (μ.D + 3) + 2 * μ.D)
  have hlKl := Real.log_nonneg hKl
  have hlKp := Real.log_nonneg hKp
  have hl8 : 0 ≤ Real.log (8 * Kr) := Real.log_nonneg (by linarith)
  have hc0 : 0 ≤ c0 := by
    have h1 := abs_nonneg (Real.log (2 * meanCoeff))
    have h2 := abs_nonneg (Real.log B)
    have h3 := abs_nonneg (Real.log C₁)
    have h4 : 0 ≤ (μ.D : ℝ) * Real.log (8 * Kr) := mul_nonneg (Nat.cast_nonneg _) hl8
    simp only [c0]
    linarith
  have hc1 : 0 ≤ c1 := by
    have h1 := abs_nonneg pw
    have h2 : 0 ≤ (μ.D : ℝ) * (μ.D + 3) + 2 * μ.D := by positivity
    simp only [c1]
    have h3 : (0 : ℝ) ≤ μ.D := Nat.cast_nonneg _
    linarith
  refine ⟨c0 + c1, by linarith, fun n hn => ?_⟩
  set H : ℝ := 2 + n with hHdef
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hH : 1 ≤ H := by linarith
  have hℓ := one_le_logH hn
  rw [← hHdef] at hℓ
  set ℓ := Real.log H
  set p := exponent μ C₀ c₀ H
  have hp0 : 0 < p := hC₀.trans_le (exponent_ge μ hC₀.le c₀ H)
  have hpK : p ≤ Kp * ℓ ^ μ.D := exponent_le μ hC₀.le hc₀ hn
  set r := Static.radius μ C₀ c₀ H
  have hm0 : (0 : ℝ) < (Layout.multiplicity μ r : ℝ) := by
    unfold Layout.multiplicity
    positivity
  have hl0 := largest_pos μ n
  have hmc := meanCoeff_pos
  -- the logarithm of each factor
  have hlog : Real.log (piPoly μ C₀ c₀ C₁ n) = Real.log (2 * meanCoeff) + Real.log (largest μ n) +
      4/9 * (Real.log B + pw * Real.log n) +
      1/72 * (Real.log (Layout.multiplicity μ r : ℝ) + Real.log C₁ + 2 * Real.log p) := by
    have hnp : (0 : ℝ) < (n : ℝ) ^ pw := Real.rpow_pos_of_pos (by linarith) _
    unfold piPoly
    rw [← hHdef]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_rpow (by positivity),
      Real.log_rpow (by positivity), Real.log_mul hB.ne' hnp.ne', Real.log_rpow (by linarith),
      Real.log_mul hm0.ne' (by positivity), Real.log_mul hC₁.ne' (by positivity), Real.log_pow]
    push_cast
    ring
  -- bounds
  have hlarge : Real.log (largest μ n) ≤ Real.log Kl + μ.D * ℓ :=
    log_le_poly hl0 hKl hH (largest_le μ n)
  have hlogn : Real.log n ≤ ℓ := Real.log_le_log (by linarith) (by linarith)
  have hlogn0 : 0 ≤ Real.log n := Real.log_nonneg hn'
  have hpw : pw * Real.log n ≤ |pw| * ℓ :=
    (mul_le_mul_of_nonneg_right (le_abs_self pw) hlogn0).trans
      (mul_le_mul_of_nonneg_left hlogn (abs_nonneg _))
  have hrr := hr n
  rw [← hHdef] at hrr
  have hmult : Real.log (Layout.multiplicity μ r : ℝ) ≤
      μ.D * (Real.log (8 * Kr) + (μ.D + 3) * ℓ) := by
    unfold Layout.multiplicity
    push_cast
    rw [Real.log_pow]
    have h4 : 4 * ((r : ℝ) + 1) ≤ (8 * Kr) * H ^ (μ.D + 3) := by
      have : (1 : ℝ) ≤ H ^ (μ.D + 3) := one_le_pow₀ hH
      nlinarith
    have h5 := log_le_poly (by positivity) (by linarith) hH h4
    push_cast at h5
    exact mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg _)
  have hlogp : Real.log p ≤ Real.log Kp + μ.D * ℓ := by
    have h1 := log_le_poly hp0 hKp (by linarith : (1:ℝ) ≤ ℓ) hpK
    have h2 : Real.log ℓ ≤ ℓ := logH_le (by linarith)
    have : (μ.D : ℝ) * Real.log ℓ ≤ μ.D * ℓ := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
    linarith
  rw [hlog]
  have hab1 := le_abs_self (Real.log (2 * meanCoeff))
  have hab2 := le_abs_self (Real.log B)
  have hab3 := le_abs_self (Real.log C₁)
  have : Real.log (2 * meanCoeff) + Real.log (largest μ n) +
      4/9 * (Real.log B + pw * Real.log n) +
      1/72 * (Real.log (Layout.multiplicity μ r : ℝ) + Real.log C₁ + 2 * Real.log p) ≤
      c0 + c1 * ℓ := by
    simp only [c0, c1]
    have e1 : (μ.D : ℝ) * (Real.log (8 * Kr) + (μ.D + 3) * ℓ) =
        μ.D * Real.log (8 * Kr) + ((μ.D : ℝ) * (μ.D + 3)) * ℓ := by ring
    rw [e1] at hmult
    have e2 : (|pw| * ℓ) = |pw| * ℓ := rfl
    linarith
  calc _ ≤ c0 + c1 * ℓ := this
    _ ≤ c0 * ℓ + c1 * ℓ := by nlinarith
    _ = (c0 + c1) * ℓ := by ring

/-- keyG is dominated by the scale. -/
theorem keyG_le (μ : Micro) {C₀ c₀ C₁ k : ℝ} (hC₀ : 0 < C₀) (hc₀ : 0 ≤ c₀) (hC₁ : 0 < C₁)
    (hk : 0 ≤ k) : ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 1 ≤ n →
      keyG μ C₀ c₀ C₁ k n ≤ K * Static.scale μ n := by
  obtain ⟨K₂, hK₂, hlog⟩ := logPoly_le μ hC₀ hc₀ hC₁
  set Kp := C₀ * (c₀ + 2) ^ μ.D + 2
  have hKp : 0 < Kp := by positivity
  have hB := Static.bound_pos μ C₀ c₀
  refine ⟨16 * Static.bound μ C₀ c₀ + 36 * Kp * (K₂ + k), by positivity, fun n hn => ?_⟩
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hℓ := one_le_logH hn
  set ℓ := Real.log (2 + n)
  have hp0 : 0 < exponent μ C₀ c₀ (2 + n) := hC₀.trans_le (exponent_ge μ hC₀.le c₀ _)
  have hpK : exponent μ C₀ c₀ (2 + n) ≤ Kp * ℓ ^ μ.D := exponent_le μ hC₀.le hc₀ hn
  have hlogn : Real.log n ≤ ℓ := Real.log_le_log (by linarith) (by linarith)
  have hX : Real.log (piPoly μ C₀ c₀ C₁ n) + k * Real.log n ≤ (K₂ + k) * ℓ := by
    have := hlog n hn
    nlinarith [mul_le_mul_of_nonneg_left hlogn hk]
  have hsc : ℓ ^ (μ.D + 1) ≤ Static.scale μ n := by
    unfold Static.scale Static.logPower
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (μ.D - 2) := one_le_pow₀ hn'
    have hD := μ.high
    have h2 : ℓ ^ (μ.D + 1) ≤ ℓ ^ (if μ.D = 2 then 4 else 2 * μ.D + 6) := by
      apply pow_le_pow_right₀ hℓ
      split_ifs with h
      · omega
      · omega
    calc ℓ ^ (μ.D + 1) ≤ ℓ ^ (if μ.D = 2 then 4 else 2 * μ.D + 6) := h2
      _ ≤ (n : ℝ) ^ (μ.D - 2) * ℓ ^ (if μ.D = 2 then 4 else 2 * μ.D + 6) :=
          le_mul_of_one_le_left (by positivity) h1
  have hsc0 : 0 ≤ Static.scale μ n := le_trans (by positivity) hsc
  unfold keyG
  have h36 : 36 * exponent μ C₀ c₀ (2 + n) * (Real.log (piPoly μ C₀ c₀ C₁ n) + k * Real.log n) ≤
      36 * Kp * (K₂ + k) * ℓ ^ (μ.D + 1) := by
    have hKk : 0 ≤ (K₂ + k) * ℓ := by positivity
    calc 36 * exponent μ C₀ c₀ (2 + n) * (Real.log (piPoly μ C₀ c₀ C₁ n) + k * Real.log n)
        ≤ 36 * exponent μ C₀ c₀ (2 + n) * ((K₂ + k) * ℓ) :=
          mul_le_mul_of_nonneg_left hX (by positivity)
      _ ≤ 36 * (Kp * ℓ ^ μ.D) * ((K₂ + k) * ℓ) := by gcongr
      _ = 36 * Kp * (K₂ + k) * ℓ ^ (μ.D + 1) := by ring
  have h36' : 36 * Kp * (K₂ + k) * ℓ ^ (μ.D + 1) ≤ 36 * Kp * (K₂ + k) * Static.scale μ n :=
    mul_le_mul_of_nonneg_left hsc (by positivity)
  nlinarith

end Barrier.Numerics
