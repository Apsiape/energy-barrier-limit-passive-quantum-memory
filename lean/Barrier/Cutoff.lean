import Statements

noncomputable section
open TwoD Real
namespace Barrier

theorem clock_ge_one {T : ℝ} (ht : 0 ≤ T) : 1 ≤ clock T :=
  le_add_of_nonneg_right (Real.log_nonneg (by linarith))

theorem rate_pos {D : ℕ} {u : ℝ} (c : ℝ) (hu : 1 ≤ u) : 0 < rate D c u := by
  unfold rate
  split
  · exact Real.exp_pos _
  · have hl : 0 < log (2+u) := log_pos (by linarith)
    have : 0 < u := by linarith
    positivity

/-- A single constant covers the small and large N/k regimes. -/
theorem planar_inversion {c a : ℝ} (hc : 0 < c) (ha : 0 < a) :
    ∃ W : ℝ, 0 < W ∧ ∀ u N k : ℝ, 0 ≤ u → 0 < N → 0 < k →
      k ≤ a * N * rate 2 c u → u ≤ W * log (2+N/k)^4 := by
  have h2 : 0 < log 2 := log_pos (by norm_num)
  let b := 1 + |log a|/log 2
  have hb : 0 < b := by unfold b; positivity
  refine ⟨(b/c)^4,by positivity,?_⟩
  intro u N k hu hn hk h
  let z := u ^ (1/4 : ℝ)
  have hz : 0 ≤ z := Real.rpow_nonneg hu _
  change k ≤ a * N * Real.exp (-c * z) at h
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)] at h
  have he : Real.exp (c*z) ≤ a * (N/k) := by
    rw [← mul_div_assoc, le_div_iff₀ hk, mul_comm]
    exact h
  have hl := Real.log_le_log (Real.exp_pos _) he
  rw [Real.log_exp, Real.log_mul ha.ne' (by positivity)] at hl
  have hx := Real.log_le_log (by positivity : 0 < N/k) (by linarith : N/k ≤ 2+N/k)
  have ht := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by linarith [div_pos hn hk] : 2 ≤ 2+N/k)
  have hb' : |log a| ≤ |log a| / log 2 * log (2+N/k) := by
    calc
      _ = |log a| / log 2 * log 2 := (div_mul_cancel₀ _ h2.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left ht (by positivity)
  have hbound : z ≤ b / c * log (2+N/k) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    unfold b
    linarith [le_abs_self (log a)]
  have hpow : z^4 = u := by
    rw [show z = u^(1/4 : ℝ) from rfl, ← Real.rpow_natCast, ← Real.rpow_mul hu]
    norm_num
  rw [← mul_pow]
  exact hpow.symm.le.trans (pow_le_pow_left₀ hz hbound _)

def scale (D L : ℕ) : ℝ := (L : ℝ)^(D-2) * log (2+(L : ℝ)) ^ bDim D

theorem scale_floor (D L : ℕ) (hl : 1 ≤ L) : (log 2) ^ bDim D ≤ scale D L := by
  have hn : (1 : ℝ) ≤ L := by exact_mod_cast hl
  have hlog : 0 ≤ log 2 := log_nonneg (by norm_num)
  have hinc := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by linarith : 2 ≤ 2+(L : ℝ))
  exact (pow_le_pow_left₀ hlog hinc _).trans
    (le_mul_of_one_le_left (pow_nonneg (hlog.trans hinc) _) (one_le_pow₀ hn))

/-- If a fixed positive amount of information is required, use a scale at
least L and enlarge it to handle all small system sizes in the same proof. -/
theorem high_inversion (D h₀ : ℕ) {a K : ℝ} (ha : 0 < a) (hK : 0 < K) :
    ∃ W : ℝ, 0 < W ∧ ∀ (L : ℕ), 1 ≤ L → ∀ u : ℝ,
      (∀ h : ℕ, h₀ ≤ h → L ≤ h → K * scale D h < u → a ≤ K / (h : ℝ)^4) →
        u ≤ W * scale D L := by
  obtain ⟨n,hn⟩ := exists_nat_gt (K/a)
  let H := max (max n h₀) 1
  have h1 : 1 ≤ H := le_max_right _ _
  have h0 : h₀ ≤ H := le_trans (le_max_right _ _) (le_max_left _ _)
  have hx : K/a < (H : ℝ) := hn.trans_le (by
    exact_mod_cast (show n ≤ H from le_trans (le_max_left _ _) (le_max_left _ _)))
  let r := (log 2)^bDim D
  have hr : 0 < r := pow_pos (log_pos (by norm_num)) _
  let W := max K (K * scale D H / r)
  have hw : 0 < W := hK.trans_le (le_max_left _ _)
  refine ⟨W,hw,?_⟩
  intro L hl u hu
  let h := max H L
  have hH : H ≤ h := le_max_left _ _
  have hL : L ≤ h := le_max_right _ _
  have hh : (1 : ℝ) ≤ h := by exact_mod_cast h1.trans hH
  have hsmall : K / (h : ℝ)^4 < a := by
    have ha' : K/a < (h : ℝ)^4 := by
      have hh' : (H : ℝ) ≤ h := by exact_mod_cast hH
      exact hx.trans_le (hh'.trans (le_self_pow₀ hh (by decide : (4 : ℕ) ≠ 0)))
    rw [div_lt_iff₀ ha] at ha'
    rw [div_lt_iff₀ (by positivity), mul_comm]
    exact ha'
  have hcut : u ≤ K * scale D h := le_of_not_gt fun hgt =>
    (not_le_of_gt hsmall) (hu h (h0.trans hH) hL hgt)
  apply hcut.trans
  rcases le_total H L with hle | hle
  · rw [show h = L from max_eq_right hle]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (hr.le.trans (scale_floor D L hl))
  · rw [show h = H from max_eq_left hle]
    have hbase : K * scale D H ≤ W * r := (div_le_iff₀ hr).mp (le_max_right _ _)
    exact hbase.trans (mul_le_mul_of_nonneg_left (scale_floor D L hl) hw.le)

theorem cutoff_of_estimates (D h₀ : ℕ) (hd : 2 ≤ D) {a c C K : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hC : 0 < C) (hK : 0 < K) :
    ∃ M : ℝ, 0 < M ∧ ∀ (L k : ℕ) (T : ℝ), 1 ≤ L → 1 ≤ k → 0 ≤ T →
    a * k ≤ C * (L : ℝ)^D * rate D c (clock T) →
    (3 ≤ D → ∀ h : ℕ, h₀ ≤ h → L ≤ h → K * scale D h < clock T →
      a * k ≤ K / (h : ℝ)^4) → Cutoff D L k T c M := by
  obtain ⟨W,hw,hp⟩ := planar_inversion hc (div_pos hC ha)
  obtain ⟨V,_,hv⟩ := high_inversion D h₀ ha hK
  let M := max (C/a) (max W V)
  have hM : C/a ≤ M := le_max_left _ _
  refine ⟨M,(div_pos hC ha).trans_le hM,?_⟩
  intro L k T hl hk ht hdens hhigh
  have hu := clock_ge_one ht
  have hn : 0 < (L : ℝ)^D := by positivity
  have hrate := rate_pos (D := D) c hu
  have hfirst : (k : ℝ) ≤ C/a * (L : ℝ)^D * rate D c (clock T) := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ ha, mul_comm]
    exact hdens
  constructor
  · exact hfirst.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM hn.le) hrate.le)
  · split
    next he =>
      subst D
      exact (hp _ _ _ (by linarith) hn (by positivity) hfirst).trans
        (mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_right _ _)) (by positivity))
    next he =>
      have hh : 3 ≤ D := by omega
      have hka : a ≤ a * k := le_mul_of_one_le_right ha.le (by exact_mod_cast hk)
      have hcut := hv L hl (clock T) (fun h h0 hL hgt => hka.trans (hhigh hh h h0 hL hgt))
      rw [mul_assoc]
      have hh' : 0 ≤ scale D L :=
        (pow_nonneg (log_nonneg (by norm_num : (1 : ℝ) ≤ 2)) _).trans (scale_floor D L hl)
      exact hcut.trans (mul_le_mul_of_nonneg_right
        (le_trans (le_max_right _ _) (le_max_right _ _)) hh')

end Barrier
