import Statements
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! Scalar inequalities for the joint Bell lemma of §17: the per-term Gibbs bound,
the log-sum inequality, a Hellinger-type lower bound and the choice of the linear constant. -/

noncomputable section
namespace Barrier.Bell

theorem term_ge {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hz : c = 0 → a = 0) :
    a - c ≤ a * Real.log (a / c) := by
  rcases ha.eq_or_lt with h | h
  · subst h
    simp only [zero_sub, zero_div, Real.log_zero, mul_zero]
    linarith
  · have hc' : 0 < c := lt_of_le_of_ne hc (fun e => h.ne' (hz e.symm))
    have h1 := Real.one_sub_inv_le_log_of_pos (div_pos h hc')
    rw [inv_div] at h1
    calc a - c = a * (1 - c / a) := by field_simp
      _ ≤ a * Real.log (a / c) := mul_le_mul_of_nonneg_left h1 h.le

theorem log_sum {ι : Type*} (s : Finset ι) (a c : ι → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i)
    (hc : ∀ i ∈ s, 0 ≤ c i) (hz : ∀ i ∈ s, c i = 0 → a i = 0) :
    (∑ i ∈ s, a i) * Real.log ((∑ i ∈ s, a i) / (∑ i ∈ s, c i)) ≤
      ∑ i ∈ s, a i * Real.log (a i / c i) := by
  rcases (Finset.sum_nonneg hc).eq_or_lt with hC | hC
  · have hc0 : ∀ i ∈ s, c i = 0 := (Finset.sum_eq_zero_iff_of_nonneg hc).mp hC.symm
    have ha0 : ∀ i ∈ s, a i = 0 := fun i hi => hz i hi (hc0 i hi)
    rw [Finset.sum_eq_zero ha0, zero_mul]
    exact le_of_eq (Finset.sum_eq_zero fun i hi => by rw [ha0 i hi, zero_mul]).symm
  · set C := ∑ i ∈ s, c i
    have hw : ∑ i ∈ s, c i / C = 1 := by rw [← Finset.sum_div]; exact div_self hC.ne'
    have hJ := Real.convexOn_mul_log.map_sum_le (t := s) (w := fun i => c i / C)
      (p := fun i => a i / c i) (fun i hi => div_nonneg (hc i hi) hC.le) hw
      (fun i hi => Set.mem_Ici.mpr (div_nonneg (ha i hi) (hc i hi)))
    have hwp : ∀ i ∈ s, c i / C * (a i / c i) = a i / C := by
      intro i hi
      by_cases h0 : c i = 0
      · rw [h0, hz i hi h0]; simp
      · field_simp
    have hr : ∀ i ∈ s, c i / C * (a i / c i * Real.log (a i / c i)) =
        (a i * Real.log (a i / c i)) / C := by
      intro i hi
      by_cases h0 : c i = 0
      · rw [h0, hz i hi h0]; simp
      · field_simp
    simp only [smul_eq_mul] at hJ
    rw [Finset.sum_congr rfl hwp, ← Finset.sum_div, Finset.sum_congr rfl hr,
      ← Finset.sum_div] at hJ
    have h2 := mul_le_mul_of_nonneg_right hJ hC.le
    rw [div_mul_cancel₀ _ hC.ne'] at h2
    calc (∑ i ∈ s, a i) * Real.log ((∑ i ∈ s, a i) / C) =
        (∑ i ∈ s, a i) / C * Real.log ((∑ i ∈ s, a i) / C) * C := by field_simp
      _ ≤ _ := h2

/-- Hellinger-type lower bound for the binary divergence term. -/
theorem gap_sq {A C : ℝ} (hC : 0 < C) (hCA : C ≤ A) (hA : A ≤ 1) :
    (A - C) ^ 2 / 4 ≤ A * Real.log (A / C) - (A - C) := by
  have hA0 : 0 < A := lt_of_lt_of_le hC hCA
  have hu : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA0
  have hv : 0 < Real.sqrt C := Real.sqrt_pos.mpr hC
  have huA : Real.sqrt A ^ 2 = A := Real.sq_sqrt hA0.le
  have hvC : Real.sqrt C ^ 2 = C := Real.sq_sqrt hC.le
  have hlog : Real.log (A / C) = 2 * Real.log (Real.sqrt A / Real.sqrt C) := by
    rw [show A / C = (Real.sqrt A / Real.sqrt C) ^ 2 by rw [div_pow, huA, hvC], Real.log_pow]
    norm_num
  have h1 : 1 - Real.sqrt C / Real.sqrt A ≤ Real.log (Real.sqrt A / Real.sqrt C) := by
    have := Real.one_sub_inv_le_log_of_pos (div_pos hu hv)
    rwa [inv_div] at this
  have h2 : 2 * Real.sqrt A ^ 2 - 2 * Real.sqrt A * Real.sqrt C ≤ A * Real.log (A / C) := by
    rw [hlog]
    have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : (0:ℝ) ≤ 2 * Real.sqrt A ^ 2)
    calc 2 * Real.sqrt A ^ 2 - 2 * Real.sqrt A * Real.sqrt C =
        2 * Real.sqrt A ^ 2 * (1 - Real.sqrt C / Real.sqrt A) := by field_simp
      _ ≤ 2 * Real.sqrt A ^ 2 * Real.log (Real.sqrt A / Real.sqrt C) := h3
      _ = A * (2 * Real.log (Real.sqrt A / Real.sqrt C)) := by rw [huA]; ring
  have hvu : Real.sqrt C ≤ Real.sqrt A := Real.sqrt_le_sqrt hCA
  have hu1 : Real.sqrt A ≤ 1 := by
    rw [show (1:ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hA
  have h4 : (Real.sqrt A + Real.sqrt C) ^ 2 ≤ 4 := by nlinarith
  have h5 : (A - C) ^ 2 = (Real.sqrt A - Real.sqrt C) ^ 2 * (Real.sqrt A + Real.sqrt C) ^ 2 := by
    have e : A - C = (Real.sqrt A - Real.sqrt C) * (Real.sqrt A + Real.sqrt C) := by
      linear_combination (-1:ℝ) * huA + hvC
    rw [e]; ring
  have h6 : (A - C) ^ 2 / 4 ≤ (Real.sqrt A - Real.sqrt C) ^ 2 := by
    rw [h5]
    have := sq_nonneg (Real.sqrt A - Real.sqrt C)
    nlinarith
  nlinarith [h2, h6, huA, hvC]

theorem log_bound {A C C₀ : ℝ} (hC : 0 < C) (hCC : C ≤ C₀) (hA0 : 0 ≤ A) (hA : A ≤ 1) :
    A * Real.log (1 / C₀) - 2 ≤ A * Real.log (A / C) - (A - C) := by
  have hC₀ : 0 < C₀ := lt_of_lt_of_le hC hCC
  rcases hA0.eq_or_lt with h | h
  · subst h
    simp only [zero_mul, zero_sub, zero_div, Real.log_zero, mul_zero]
    linarith
  have h1 : A - 1 ≤ A * Real.log A := by
    have h0 := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos h) h.le
    calc A - 1 = A * (1 - A⁻¹) := by field_simp
      _ ≤ _ := h0
  have h2 : Real.log C ≤ Real.log C₀ := Real.log_le_log hC hCC
  have h3 : Real.log (A / C) = Real.log A - Real.log C := Real.log_div h.ne' hC.ne'
  have h4 : Real.log (1 / C₀) = - Real.log C₀ := by rw [one_div, Real.log_inv]
  rw [h3, h4]
  nlinarith [mul_le_mul_of_nonneg_left h2 h.le]

theorem pow_log (k : ℕ) : (k : ℝ) * Real.log 2 - Real.log 2 ≤ Real.log (1 / (2 / (2 ^ k + 1))) := by
  rw [one_div_div, Real.log_div (by positivity) (by norm_num)]
  have h : Real.log ((2:ℝ) ^ k) ≤ Real.log (2 ^ k + 1) :=
    Real.log_le_log (by positivity) (by linarith)
  rw [Real.log_pow] at h
  linarith

/-- The linear constant of the joint Bell lemma. -/
theorem bell_scalar {δ : ℝ} (hδ : 0 < δ) :
    ∃ a : ℝ, 0 < a ∧ ∀ k : ℕ, 1 ≤ k → ∀ A C y : ℝ, 0 < C → C ≤ A → A ≤ 1 →
      C ≤ 2 / (2 ^ k + 1) → 2 * δ / 3 ≤ A - C →
      A * Real.log (A / C) - (A - C) ≤ y → a * k ≤ y := by
  have hL : 0 < Real.log 2 := Real.log_pos one_lt_two
  set L := Real.log 2
  set K : ℝ := 2 + 6 / (δ * L)
  have hK : 0 < K := by positivity
  refine ⟨min (δ * L / 3) (δ ^ 2 / (9 * K)), by positivity, ?_⟩
  intro k hk A C y hC hCA hA hC₀ hgap hy
  have hy1 : δ ^ 2 / 9 ≤ y := by
    have h0 := gap_sq hC hCA hA
    nlinarith
  have hy2 : (2 * δ / 3) * (k * L - L) - 2 ≤ y := by
    have h1 := log_bound hC hC₀ (by linarith) hA
    have hl := pow_log k
    have hA' : 2 * δ / 3 ≤ A := by linarith
    have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
    have hl0 : 0 ≤ (k : ℝ) * L - L := by nlinarith
    nlinarith [mul_le_mul hA' hl hl0 (by linarith)]
  by_cases hkK : K ≤ k
  · have hk0 : (0:ℝ) ≤ k := by positivity
    calc min (δ * L / 3) (δ ^ 2 / (9 * K)) * k ≤ δ * L / 3 * k :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) hk0
      _ ≤ (2 * δ / 3) * (k * L - L) - 2 := by
          have h6 : δ * L * (6 / (δ * L)) = 6 := by field_simp
          have h7 : δ * L * (K - 2) = 6 := by simp only [K, add_sub_cancel_left]; exact h6
          nlinarith [mul_le_mul_of_nonneg_left hkK (mul_pos hδ hL).le]
      _ ≤ y := hy2
  · replace hkK := not_le.mp hkK
    have hk0 : (0:ℝ) ≤ k := by positivity
    calc min (δ * L / 3) (δ ^ 2 / (9 * K)) * k ≤ δ ^ 2 / (9 * K) * k :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hk0
      _ ≤ δ ^ 2 / (9 * K) * K := mul_le_mul_of_nonneg_left hkK.le (by positivity)
      _ = δ ^ 2 / 9 := by field_simp
      _ ≤ y := hy1

end Barrier.Bell
