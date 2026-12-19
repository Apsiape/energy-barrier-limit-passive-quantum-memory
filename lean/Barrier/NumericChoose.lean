import Barrier.NumericHigh

/-! The choice of scale for Theorem A: for every large clock u there is a scale n with
K·scale n ≤ u − 2 and K₃ log²(2+n)/n² ≤ C·rate D c u. In the plane n ≈ exp(((u−2)/K)^{1/4});
for D ≥ 3, n ≈ (κ(u−2)/log^{b}(2+u))^{1/(D−2)}. -/

noncomputable section
open Filter Topology Set
namespace Barrier.Numerics

/-- y² ≤ 4 e^y for y ≥ 0. -/
theorem sq_le_exp {y : ℝ} (hy : 0 ≤ y) : y ^ 2 ≤ 4 * Real.exp y := by
  have h1 : y / 2 + 1 ≤ Real.exp (y / 2) := Real.add_one_le_exp _
  have h2 : Real.exp y = Real.exp (y / 2) ^ 2 := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [h2]
  nlinarith

theorem choose2 {K K₃ : ℝ} (hK : 0 < K) (hK₃ : 0 < K₃) (N : ℕ) :
    ∃ c C u₀ : ℝ, 0 < c ∧ 0 < C ∧ 4 ≤ u₀ ∧ ∀ u : ℝ, u₀ ≤ u → ∃ n : ℕ, N ≤ n ∧ 1 ≤ n ∧
      K * scale 2 n ≤ u - 2 ∧ K₃ * Real.log (2 + n) ^ 2 / (n : ℝ) ^ 2 ≤ C * rate 2 c u := by
  set Y₀ := max 2 (Real.log ((N : ℝ) + 6))
  have hY₀ : 2 ≤ Y₀ := le_max_left _ _
  refine ⟨(1 / (2 * K)) ^ ((1:ℝ)/4), 16 * K₃, max 4 (2 + K * Y₀ ^ 4), by positivity, by positivity,
    le_max_left _ _, fun u hu => ?_⟩
  have hu4 : 4 ≤ u := le_trans (le_max_left _ _) hu
  have huY : 2 + K * Y₀ ^ 4 ≤ u := le_trans (le_max_right _ _) hu
  set x := (u - 2) / K with hxdef
  have hx0 : 0 ≤ x := div_nonneg (by linarith) hK.le
  set y := x ^ ((1:ℝ)/4) with hydef
  have hy0 : 0 ≤ y := Real.rpow_nonneg hx0 _
  have hy4 : y ^ 4 = x := by
    rw [hydef, ← Real.rpow_natCast, ← Real.rpow_mul hx0]
    norm_num
  have hyY : Y₀ ≤ y := by
    have hxY : Y₀ ^ 4 ≤ x := by
      rw [hxdef, le_div_iff₀ hK]
      linarith
    by_contra hlt
    push_neg at hlt
    have := pow_lt_pow_left₀ hlt hy0 (by norm_num : (4:ℕ) ≠ 0)
    linarith
  have hey : (N : ℝ) + 6 ≤ Real.exp y := by
    calc (N : ℝ) + 6 = Real.exp (Real.log ((N : ℝ) + 6)) := (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp y := Real.exp_le_exp.mpr ((le_max_right _ _).trans hyY)
  set F := ⌊Real.exp y⌋₊ with hFdef
  have hF1 : (F : ℝ) ≤ Real.exp y := Nat.floor_le (Real.exp_pos _).le
  have hF2 : Real.exp y < F + 1 := Nat.lt_floor_add_one _
  have hFN : N + 6 ≤ F := Nat.le_floor (by push_cast; linarith)
  refine ⟨F - 2, by omega, by omega, ?_, ?_⟩
  · have hc : ((F - 2 : ℕ) : ℝ) = (F : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega)]
      norm_num
    have hF6 : (6 : ℝ) ≤ F := by exact_mod_cast (by omega : 6 ≤ F)
    have hlog : Real.log (2 + ((F - 2 : ℕ) : ℝ)) ≤ y := by
      rw [hc, show (2 : ℝ) + ((F : ℝ) - 2) = F by ring, Real.log_le_iff_le_exp (by linarith)]
      exact hF1
    have hlog0 : 0 ≤ Real.log (2 + ((F - 2 : ℕ) : ℝ)) :=
      Real.log_nonneg (by have := Nat.cast_nonneg (α := ℝ) (F - 2); linarith)
    unfold scale bDim
    simp only [if_true, pow_zero, one_mul, Nat.sub_self]
    have := pow_le_pow_left₀ hlog0 hlog 4
    rw [hy4, hxdef] at this
    have := mul_le_mul_of_nonneg_left this hK.le
    rw [mul_div_cancel₀ _ hK.ne'] at this
    exact this
  · have hc : ((F - 2 : ℕ) : ℝ) = (F : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega)]
      norm_num
    rw [hc, show (2 : ℝ) + ((F : ℝ) - 2) = F by ring]
    have hF6 : (6 : ℝ) ≤ F := by exact_mod_cast (by omega : 6 ≤ F)
    have hn : Real.exp y / 2 ≤ (F : ℝ) - 2 := by linarith
    have hlog : Real.log F ≤ y := by
      rw [Real.log_le_iff_le_exp (by linarith)]
      exact hF1
    have hlog0 : 0 ≤ Real.log F := Real.log_nonneg (by linarith)
    have hey0 := Real.exp_pos y
    have hsq := sq_le_exp hy0
    have h1 : Real.log F ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ hlog0 hlog 2
    have h2 : (Real.exp y / 2) ^ 2 ≤ ((F : ℝ) - 2) ^ 2 := pow_le_pow_left₀ (by positivity) hn 2
    have h3 : K₃ * Real.log F ^ 2 / ((F : ℝ) - 2) ^ 2 ≤ 16 * K₃ * Real.exp (-y) := by
      rw [div_le_iff₀ (by nlinarith), Real.exp_neg]
      have e : Real.exp y * (Real.exp y)⁻¹ = 1 := mul_inv_cancel₀ hey0.ne'
      have key : K₃ * Real.log F ^ 2 ≤ K₃ * (4 * Real.exp y) :=
        mul_le_mul_of_nonneg_left (h1.trans hsq) hK₃.le
      have key2 : 16 * K₃ * (Real.exp y)⁻¹ * (Real.exp y / 2) ^ 2 = K₃ * (4 * Real.exp y) := by
        field_simp
        ring
      calc K₃ * Real.log F ^ 2 ≤ K₃ * (4 * Real.exp y) := key
        _ = 16 * K₃ * (Real.exp y)⁻¹ * (Real.exp y / 2) ^ 2 := key2.symm
        _ ≤ 16 * K₃ * (Real.exp y)⁻¹ * ((F : ℝ) - 2) ^ 2 := by gcongr
    refine h3.trans ?_
    unfold rate
    simp only [if_true]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    have hu0 : 0 ≤ u := by linarith
    have : (1 / (2 * K)) ^ ((1:ℝ)/4) * u ^ ((1:ℝ)/4) ≤ y := by
      rw [← Real.mul_rpow (by positivity) hu0, hydef]
      apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
      rw [hxdef, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) hK]
      nlinarith
    linarith

theorem choose3 {D : ℕ} (hD : 3 ≤ D) {K K₃ : ℝ} (hK : 0 < K) (hK₃ : 0 < K₃) (N : ℕ) :
    ∃ c C u₀ : ℝ, 0 < c ∧ 0 < C ∧ 4 ≤ u₀ ∧ ∀ u : ℝ, u₀ ≤ u → ∃ n : ℕ, N ≤ n ∧ 1 ≤ n ∧
      K * scale D n ≤ u - 2 ∧ K₃ * Real.log (2 + n) ^ 2 / (n : ℝ) ^ 2 ≤ C * rate D c u := by
  set b := bDim D with hbdef
  set m : ℕ := D - 2 with hmdef
  have hm : m ≠ 0 := by omega
  set e : ℝ := (m : ℝ) with hedef
  have he : 1 ≤ e := by rw [hedef]; exact_mod_cast (by omega : 1 ≤ m)
  have he' : (D : ℝ) - 2 = e := by rw [hedef, hmdef, Nat.cast_sub (by omega)]; norm_num
  set q : ℝ := (m : ℝ)⁻¹ with hqdef
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 := by rw [hqdef]; exact inv_le_one_of_one_le₀ he
  set κ := min 1 (1 / K) with hκdef
  have hκ0 : 0 < κ := lt_min one_pos (by positivity)
  have hκ1 : κ ≤ 1 := min_le_left _ _
  have hKκ : K * κ ≤ 1 := by
    have := min_le_right 1 (1 / K)
    calc K * κ ≤ K * (1 / K) := mul_le_mul_of_nonneg_left this hK.le
      _ = 1 := by field_simp
  set M : ℝ := ((N : ℝ) + 2) ^ m with hMdef
  have hM : 1 ≤ M := one_le_pow₀ (by have := Nat.cast_nonneg (α := ℝ) N; linarith)
  set ε := κ / (4 * M) with hεdef
  have hε : 0 < ε := by positivity
  have hlo := (Real.isLittleO_pow_log_id_atTop (n := b)).def hε
  have ht : Tendsto (fun u : ℝ => (2 : ℝ) + u) atTop atTop := tendsto_atTop_add_const_left _ _ tendsto_id
  obtain ⟨u₁, hu₁⟩ := eventually_atTop.mp ((ht.eventually hlo).and (eventually_ge_atTop (0:ℝ)))
  set C := 4 * K₃ * ((κ / 2) ^ (2 * q))⁻¹
  refine ⟨1, C, max 6 u₁, one_pos, by positivity, le_trans (by norm_num) (le_max_left _ _),
    fun u hu => ?_⟩
  have hu6 : 6 ≤ u := le_trans (le_max_left _ _) hu
  have hlb := (hu₁ u (le_trans (le_max_right _ _) hu)).1
  set ℓ := Real.log (2 + u) with hℓdef
  have hℓ1 : 1 ≤ ℓ := by
    have he3 : Real.exp 1 ≤ 2 + u := by
      have := Real.exp_one_lt_d9
      linarith
    calc (1:ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ ℓ := Real.log_le_log (Real.exp_pos _) he3
  have hℓ0 : 0 < ℓ := by linarith
  set Lb := ℓ ^ b with hLbdef
  have hLb1 : 1 ≤ Lb := one_le_pow₀ hℓ1
  have hLbε : Lb ≤ ε * (2 + u) := by
    simp only [Function.comp, id, Real.norm_eq_abs] at hlb
    rw [abs_of_nonneg (by positivity), abs_of_pos (by linarith)] at hlb
    exact hlb
  set A := κ * (u - 2) / Lb with hAdef
  have hA0 : 0 < A := by rw [hAdef]; apply div_pos (by nlinarith) (by linarith)
  have hAM : M ≤ A := by
    have h1 : κ * (u - 2) / (ε * (2 + u)) ≤ A := by
      rw [hAdef]
      exact div_le_div_of_nonneg_left (by nlinarith) (by linarith) hLbε
    have h2 : M ≤ κ * (u - 2) / (ε * (2 + u)) := by
      rw [le_div_iff₀ (by positivity), hεdef]
      field_simp
      nlinarith
    linarith
  have hAu : A ≤ u := by
    rw [hAdef, div_le_iff₀ (by linarith)]
    nlinarith
  set X := A ^ q with hXdef
  have hXN : (N : ℝ) + 2 ≤ X := by
    have h := Real.rpow_le_rpow (by positivity) hAM hq0
    rw [hMdef, hqdef, Real.pow_rpow_inv_natCast (by positivity) hm] at h
    exact h
  have hXA : X ≤ A := by
    have hA1 : 1 ≤ A := hM.trans hAM
    calc X = A ^ q := rfl
      _ ≤ A ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le hA1 hq1
      _ = A := Real.rpow_one A
  have hXm : X ^ m = A := by rw [hXdef, hqdef]; exact Real.rpow_inv_natCast_pow hA0.le hm
  set n := ⌊X⌋₊ with hndef
  have hn1 : (n : ℝ) ≤ X := Nat.floor_le (by positivity)
  have hn2 : X < n + 1 := Nat.lt_floor_add_one X
  have hnN : N + 2 ≤ n := Nat.le_floor (by push_cast; linarith)
  refine ⟨n, by omega, by omega, ?_, ?_⟩
  · have hnu : (n : ℝ) ≤ u := hn1.trans (hXA.trans hAu)
    have hlog : Real.log (2 + n) ≤ ℓ := Real.log_le_log (by positivity) (by linarith)
    have hlog0 : 0 ≤ Real.log (2 + n) := Real.log_nonneg (by have := Nat.cast_nonneg (α := ℝ) n; linarith)
    unfold scale
    rw [← hbdef, ← hmdef]
    have h1 : (n : ℝ) ^ m ≤ A := hXm ▸ pow_le_pow_left₀ (Nat.cast_nonneg _) hn1 m
    have h2 : Real.log (2 + n) ^ b ≤ Lb := pow_le_pow_left₀ hlog0 hlog b
    have h3 : A * Lb = κ * (u - 2) := by rw [hAdef]; field_simp
    calc K * ((n : ℝ) ^ m * Real.log (2 + n) ^ b) ≤ K * (A * Lb) := by gcongr
      _ = K * κ * (u - 2) := by rw [h3]; ring
      _ ≤ 1 * (u - 2) := mul_le_mul_of_nonneg_right hKκ (by linarith)
      _ = u - 2 := one_mul _
  · have hnu : (n : ℝ) ≤ u := hn1.trans (hXA.trans hAu)
    have hlog : Real.log (2 + n) ≤ ℓ := Real.log_le_log (by positivity) (by linarith)
    have hlog0 : 0 ≤ Real.log (2 + n) := Real.log_nonneg (by have := Nat.cast_nonneg (α := ℝ) n; linarith)
    have hX2 : 2 ≤ X := by have := Nat.cast_nonneg (α := ℝ) N; linarith
    have hnX : X / 2 ≤ n := by linarith
    have hn0 : 0 < (n : ℝ) := by linarith
    have hB0 : 0 < κ * u / (2 * Lb) := by positivity
    have hBA : κ * u / (2 * Lb) ≤ A := by
      rw [hAdef, div_le_div_iff₀ (by positivity) (by linarith)]
      have hLb0 : (0:ℝ) ≤ Lb := by linarith
      have := mul_nonneg (mul_nonneg hκ0.le hLb0) (by linarith : (0:ℝ) ≤ u - 4)
      nlinarith [this]
    have hX2q : (κ * u / (2 * Lb)) ^ (2 * q) ≤ X ^ 2 := by
      rw [hXdef, ← Real.rpow_natCast, ← Real.rpow_mul hA0.le]
      have : q * ((2 : ℕ) : ℝ) = 2 * q := by push_cast; ring
      rw [this]
      exact Real.rpow_le_rpow hB0.le hBA (by positivity)
    have hsplit : (κ * u / (2 * Lb)) ^ (2 * q) =
        (κ / 2) ^ (2 * q) * u ^ (2 * q) / ℓ ^ ((b : ℝ) * (2 * q)) := by
      rw [show κ * u / (2 * Lb) = (κ / 2) * u / Lb by field_simp]
      rw [Real.div_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by linarith),
        hLbdef, ← Real.rpow_natCast, ← Real.rpow_mul hℓ0.le]
    have hpos : 0 < (κ / 2) ^ (2 * q) * u ^ (2 * q) / ℓ ^ ((b : ℝ) * (2 * q)) := by positivity
    have hlhs : K₃ * Real.log (2 + n) ^ 2 / (n : ℝ) ^ 2 ≤ 4 * K₃ * ℓ ^ 2 / X ^ 2 := by
      have h1 : K₃ * Real.log (2 + n) ^ 2 ≤ K₃ * ℓ ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog0 hlog 2) hK₃.le
      have h2 : X ^ 2 / 4 ≤ (n : ℝ) ^ 2 := by
        have h3 := pow_le_pow_left₀ (by positivity) hnX 2
        calc X ^ 2 / 4 = (X / 2) ^ 2 := by ring
          _ ≤ (n : ℝ) ^ 2 := h3
      calc K₃ * Real.log (2 + n) ^ 2 / (n : ℝ) ^ 2 ≤ K₃ * ℓ ^ 2 / (n : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right h1 (by positivity)
        _ ≤ K₃ * ℓ ^ 2 / (X ^ 2 / 4) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) h2
        _ = 4 * K₃ * ℓ ^ 2 / X ^ 2 := by field_simp
    refine hlhs.trans ?_
    calc 4 * K₃ * ℓ ^ 2 / X ^ 2 ≤ 4 * K₃ * ℓ ^ 2 /
          ((κ / 2) ^ (2 * q) * u ^ (2 * q) / ℓ ^ ((b : ℝ) * (2 * q))) := by
          rw [← hsplit]
          exact div_le_div_of_nonneg_left (by positivity) (by rw [hsplit]; exact hpos) hX2q
      _ = C * (u ^ (-(2 * q)) * ℓ ^ (2 + (b : ℝ) * (2 * q))) := by
          rw [Real.rpow_neg (by linarith), Real.rpow_add hℓ0, Real.rpow_two]
          simp only [C]
          field_simp
      _ = C * rate D 1 u := by
          unfold rate
          rw [if_neg (by omega), he', ← hℓdef, ← hbdef]
          congr 2
          · rw [hqdef, ← hedef]
            field_simp
          · rw [hqdef, ← hedef]
            field_simp

end Barrier.Numerics
