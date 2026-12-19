import Barrier.Entropy

noncomputable section
open TwoD Real
namespace Barrier

/-- Exact entropy remainder, including the normalization by 1+t. -/
theorem omegaD_expand (d : ℝ) {t : ℝ} (ht : 0 < t) :
    omegaD d t = 2*t*log d + (1+t)*log (1+t) - t*log t := by
  have hp : 0 < 1 + t := by linarith
  unfold omegaD Real.binEntropy
  rw [show 1 - t/(1+t) = 1/(1+t) by field_simp; ring,
    Real.log_inv, Real.log_inv, Real.log_div ht.ne' hp.ne', Real.log_div one_ne_zero hp.ne',
    Real.log_one]
  field_simp
  ring

theorem omegaD_le (d : ℝ) {t b : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (hl : -b ≤ log t) :
    omegaD d t ≤ t * (2*(1+log d) + b) := by
  have h1 : log (1+t) ≤ t := by
    linarith [Real.log_le_sub_one_of_pos (show 0 < 1+t by linarith)]
  have h2 : (1+t)*log (1+t) ≤ 2*t :=
    (mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 1+t)).trans
      (mul_le_mul_of_nonneg_right (by linarith : 1+t ≤ 2) ht.le)
  rw [omegaD_expand d ht]
  linarith [mul_le_mul_of_nonneg_left hl ht.le]

/-- Choose k with C k z ≥ 1. The cap is at least min(1,z), which controls its log. -/
theorem choose_block {C z : ℝ} (hc : 0 < C) (hz : 0 < z) :
    ∃ k : ℕ, 1 ≤ k ∧ 1 ≤ (k : ℝ) * (C*z) ∧
      min 1 z ≤ min 1 (C*k*z^2) ∧ min 1 (C*k*z^2) ≤ (1+C)*z := by
  let k := ⌈1 / (C*z)⌉₊
  have hp : 0 < C*z := mul_pos hc hz
  have hlo : 1 ≤ (k : ℝ) * (C*z) := (div_le_iff₀ hp).mp (Nat.le_ceil _)
  have hhi : (k : ℝ) * (C*z) ≤ 1 + C*z := by
    have h := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (by positivity : 0 ≤ 1/(C*z))).le hp.le
    rw [add_mul, div_mul_cancel₀ _ hp.ne', one_mul] at h
    exact h
  refine ⟨k, Nat.one_le_ceil_iff.mpr (by positivity), hlo, min_le_min le_rfl ?_, ?_⟩
  · linarith [mul_le_mul_of_nonneg_right hlo hz.le]
  · rcases le_total 1 z with h | h
    · exact (min_le_left _ _).trans (by nlinarith)
    · apply (min_le_right _ _).trans
      have h' : (k : ℝ) * (C*z) ≤ 1+C :=
        hhi.trans (by nlinarith)
      linarith [mul_le_mul_of_nonneg_right h' hz.le]

theorem costRate_zero : costRate 0 = 0 := by
  simp [costRate]

theorem cost_zero_of_blocks {e h : ℝ}
    (hb : ∀ k : ℕ, 1 ≤ k → e ≤ h / k) : e ≤ 0 := by
  by_contra! he
  obtain ⟨n, hn⟩ := exists_nat_gt (h / e)
  have hn' : h/e < ((n+1 : ℕ) : ℝ) := by push_cast; linarith
  have ha := (div_lt_iff₀ he).mp hn'
  have hb' := (le_div_iff₀ (by positivity : (0 : ℝ) < ((n+1 : ℕ) : ℝ))).mp
    (hb (n+1) (by omega))
  linarith

theorem optimize_cost {e h d x C : ℝ} (hh : 0 ≤ h) (hd : 1 ≤ d)
    (hx : 0 ≤ x) (hc : 0 < C)
    (hb : ∀ k : ℕ, 1 ≤ k → e ≤ h / k + omegaD d (min 1 (C * k * x ^ (1/4 : ℝ)))) :
    e ≤ (2*(1+C)) * (1 + log d + h) * costRate x := by
  rcases hx.eq_or_lt with h0 | hx
  · subst x
    rw [costRate_zero, mul_zero]
    apply cost_zero_of_blocks (h := h)
    intro k hk
    simpa [omegaD, Real.zero_rpow (by norm_num : (1/4 : ℝ) ≠ 0), Real.binEntropy] using hb k hk
  let z := x ^ (1/8 : ℝ)
  have hz : 0 < z := Real.rpow_pos_of_pos hx _
  have hz2 : x ^ (1/4 : ℝ) = z^2 := by
    rw [show (1/4 : ℝ) = 1/8 * 2 by norm_num, Real.rpow_mul hx.le, Real.rpow_two]
  obtain ⟨k,hk,hlo,hmin,hmax⟩ := choose_block hc hz
  let t := min 1 (C*k*z^2)
  have ht : 0 < t := lt_of_lt_of_le (lt_min zero_lt_one hz) hmin
  have hlog : -|log x| ≤ log t := by
    apply le_trans _ (Real.log_le_log (lt_min zero_lt_one hz) hmin)
    rcases le_total 1 z with h | h
    · rw [min_eq_left h, Real.log_one]
      exact neg_nonpos.mpr (abs_nonneg _)
    · rw [min_eq_right h, show z = x ^ (1/8 : ℝ) from rfl, Real.log_rpow hx]
      linarith [neg_abs_le (log x), abs_nonneg (log x)]
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hm : h / k ≤ h * (C*z) := by
    rw [div_le_iff₀ hkpos]
    linarith [mul_le_mul_of_nonneg_left hlo hh]
  have hd' := Real.log_nonneg hd
  have hest := hb k hk
  rw [hz2] at hest
  have homega := omegaD_le d ht (min_le_left _ _) hlog
  have hu : 2 * (1+log d) + |log x| ≤ 2 * (1+log d) * (1 + |log x|) := by
    nlinarith [abs_nonneg (log x), mul_nonneg hd' (abs_nonneg (log x))]
  have hh' : C ≤ 2 * (1+C) * (1 + |log x|) := by
    nlinarith [abs_nonneg (log x), mul_nonneg hc.le (abs_nonneg (log x))]
  calc
    e ≤ h * (C*z) + (1+C)*z * (2*(1+log d)*(1+|log x|)) :=
      hest.trans (add_le_add hm (homega.trans (mul_le_mul hmax hu (by positivity) (by positivity))))
    _ ≤ h * ((2*(1+C)*(1+|log x|))*z) + (1+C)*z * (2*(1+log d)*(1+|log x|)) :=
      add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh' hz.le) hh) le_rfl
    _ = _ := by unfold costRate; dsimp [z]; ring

theorem CostAt.optimized {A S B : Type} [Fintype A] [Fintype S] [Fintype B]
    [DecidableEq A] [DecidableEq S] [DecidableEq B] {ρ : Op (A × S × B)}
    {C : ℝ} (hb : CostAt C ρ) (hc : 0 < C) (h : State ρ) : CostOptimized (2*(1+C)) ρ :=
  optimize_cost h.right.left.entropy_nonneg h.smaller_ge_one h.cmi_nonneg hc hb

end Barrier
