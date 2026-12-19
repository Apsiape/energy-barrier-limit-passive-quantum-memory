import Statements
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! A finite weighted family of orthonormal bases whose basis projectors form a
complex projective 2-design: the computational basis with weight 1/(q+1) and the
Fourier basis twisted by independent fourth-root phases with total weight q/(q+1).
This replaces the Haar-random basis of §17. -/

noncomputable section
open Matrix TwoD
open scoped ComplexConjugate
namespace Barrier.Bell

/-- Fourth-root phases. -/
def chi (t : Fin 4) : ℂ := Complex.I ^ (t : ℕ)

theorem I_pow_four : Complex.I ^ 4 = 1 := by
  rw [show (4:ℕ) = 2 * 2 from rfl, pow_mul, Complex.I_sq]
  norm_num

theorem chi_add (a b : Fin 4) : chi (a + b) = chi a * chi b := by
  unfold chi
  rw [Fin.val_add, ← pow_eq_pow_mod _ I_pow_four, pow_add]

theorem chi_one : chi 1 = Complex.I := by simp [chi]

theorem star_I_mul : star Complex.I * Complex.I = 1 := by
  rw [Complex.star_def, Complex.conj_I]
  simp

theorem star_chi_mul (t : Fin 4) : star (chi t) * chi t = 1 := by
  unfold chi
  rw [star_pow, ← mul_pow, star_I_mul, one_pow]

theorem chi_mul_star (t : Fin 4) : chi t * star (chi t) = 1 := by
  rw [mul_comm, star_chi_mul]

/-- The primitive q-th root. -/
def zeta (q : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / q)

theorem zeta_prim {q : ℕ} (hq : 0 < q) : IsPrimitiveRoot (zeta q) q :=
  Complex.isPrimitiveRoot_exp q hq.ne'

theorem star_zeta_mul {q : ℕ} (hq : 0 < q) : star (zeta q) * zeta q = 1 := by
  have hn : ‖zeta q‖ = 1 := (zeta_prim hq).norm'_eq_one hq.ne'
  rw [Complex.star_def, Complex.conj_mul', hn]
  simp

def four (q : ℕ) (m x : Fin q) : ℂ := zeta q ^ ((m : ℕ) * (x : ℕ))

theorem star_four_mul {q : ℕ} (hq : 0 < q) (m x : Fin q) :
    star (four q m x) * four q m x = 1 := by
  unfold four
  rw [star_pow, ← mul_pow, star_zeta_mul hq, one_pow]

theorem four_sum {q : ℕ} (hq : 0 < q) (x x' : Fin q) :
    ∑ m : Fin q, four q m x * star (four q m x') = if x = x' then (q : ℂ) else 0 := by
  have hz := zeta_prim hq
  let r : ℂ := zeta q ^ (x : ℕ) * star (zeta q) ^ (x' : ℕ)
  have hr (m : Fin q) : four q m x * star (four q m x') = r ^ (m : ℕ) := by
    simp only [four, r, star_pow, mul_pow, ← pow_mul]
    ring
  simp_rw [hr]
  rw [Fin.sum_univ_eq_sum_range (fun m => r ^ m) q]
  have hs : star (zeta q) = (zeta q)⁻¹ :=
    (eq_inv_of_mul_eq_one_left (star_zeta_mul hq))
  split
  · subst x'
    have : r = 1 := by
      simp only [r, hs, inv_pow]
      exact mul_inv_cancel₀ (pow_ne_zero _ (hz.ne_zero hq.ne'))
    simp [this]
  · rename_i hne
    have h1 : r ≠ 1 := by
      intro h
      simp only [r, hs, inv_pow] at h
      have h2 : zeta q ^ (x : ℕ) = zeta q ^ (x' : ℕ) := by
        have h3 := mul_inv_eq_one₀ (pow_ne_zero (x' : ℕ) (hz.ne_zero hq.ne')) |>.mp h
        exact h3
      exact hne (Fin.ext (hz.pow_inj x.isLt x'.isLt h2))
    rw [geom_sum_eq h1]
    have hq' : r ^ q = 1 := by
      simp only [r, hs, inv_pow, mul_pow, ← pow_mul]
      rw [mul_comm (x : ℕ) q, mul_comm (x' : ℕ) q, pow_mul, pow_mul, hz.pow_eq_one]
      simp
    rw [hq']
    simp

/-- The basis family: `none` is computational, `some θ` is the phased Fourier basis. -/
abbrev Choice (q : ℕ) := Option (Fin q → Fin 4)

def vec {q : ℕ} : Choice q → Fin q → Fin q → ℂ
  | none, m, x => if m = x then 1 else 0
  | some θ, m, x => ((Real.sqrt q)⁻¹ : ℝ) * chi (θ x) * four q m x

def weight (q : ℕ) : Choice q → ℝ
  | none => ((q : ℝ) + 1)⁻¹
  | some _ => (q : ℝ) / (((q : ℝ) + 1) * 4 ^ q)

theorem weight_nonneg (q : ℕ) (b : Choice q) : 0 ≤ weight q b := by
  cases b <;> simp only [weight] <;> positivity

theorem weight_sum {q : ℕ} : ∑ b, weight q b = 1 := by
  rw [Fintype.sum_option]
  simp only [weight, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    nsmul_eq_mul]
  have h4 : (0 : ℝ) < 4 ^ q := by positivity
  have hq : (0 : ℝ) < (q : ℝ) + 1 := by positivity
  push_cast
  field_simp
  ring

theorem real_sq_inv {q : ℕ} (hq : 0 < q) :
    (((Real.sqrt q)⁻¹ : ℝ) : ℂ) * (((Real.sqrt q)⁻¹ : ℝ) : ℂ) = (q : ℂ)⁻¹ := by
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg q)]
  push_cast
  rfl

/-- Completeness of every basis in the family. -/
theorem vec_complete {q : ℕ} (hq : 0 < q) (b : Choice q) (x x' : Fin q) :
    ∑ m, vec b m x * star (vec b m x') = if x = x' then 1 else 0 := by
  cases b with
  | none =>
    simp only [vec]
    by_cases h : x = x'
    · subst h; simp
    · simp [h, apply_ite star, ite_mul, mul_ite]
      intro hx; exact h hx.symm
  | some θ =>
    simp only [vec]
    have he (m : Fin q) : (((Real.sqrt q)⁻¹ : ℝ) : ℂ) * chi (θ x) * four q m x *
        star ((((Real.sqrt q)⁻¹ : ℝ) : ℂ) * chi (θ x') * four q m x') =
        ((((Real.sqrt q)⁻¹ : ℝ) : ℂ) * (((Real.sqrt q)⁻¹ : ℝ) : ℂ)) *
          (chi (θ x) * star (chi (θ x'))) * (four q m x * star (four q m x')) := by
      simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
      ring
    simp_rw [he]
    rw [← Finset.mul_sum, four_sum hq, real_sq_inv hq]
    split
    · rename_i h; subst h
      rw [chi_mul_star]
      rw [mul_one]; exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hq.ne' : (q : ℂ) ≠ 0)
    · simp

theorem vec_complete' {q : ℕ} (hq : 0 < q) (b : Choice q) (x x' : Fin q) :
    ∑ m, star (vec b m x) * vec b m x' = if x = x' then 1 else 0 := by
  have h := congrArg star (vec_complete hq b x x')
  rw [star_sum] at h
  simp only [star_mul', star_star] at h
  rw [show (∑ m, star (vec b m x) * vec b m x') = ∑ m, vec b m x' * star (vec b m x) from
    Finset.sum_congr rfl fun _ _ => mul_comm _ _]
  rw [vec_complete hq b x' x]
  by_cases hx : x = x' <;> simp [hx, eq_comm]

variable {q : ℕ}

def phase (x y x' y' : Fin q) (θ : Fin q → Fin 4) : ℂ :=
  star (chi (θ x)) * chi (θ y) * chi (θ x') * star (chi (θ y'))

def bump (w c : Fin q) : ℂ := if w = c then Complex.I else 1

def tick (c : Fin q) : Fin q → Fin 4 := Pi.single c 1

theorem tick_apply (c w : Fin q) : tick c w = if w = c then 1 else 0 := by
  simp [tick, Pi.single_apply]

theorem shift_apply (θ : Fin q → Fin 4) (c w : Fin q) :
    chi ((θ + tick c) w) = chi (θ w) * bump w c := by
  rw [Pi.add_apply, chi_add, tick_apply, bump]
  split
  · rw [chi_one]
  · simp [chi]

theorem phase_shift (x y x' y' c : Fin q) (θ : Fin q → Fin 4) :
    phase x y x' y' (θ + tick c) = phase x y x' y' θ *
      (star (bump x c) * bump y c * bump x' c * star (bump y' c)) := by
  simp only [phase, shift_apply, star_mul']
  ring

theorem sum_zero_of_shift (x y x' y' c : Fin q)
    (hu : star (bump x c) * bump y c * bump x' c * star (bump y' c) ≠ 1) :
    ∑ θ, phase x y x' y' θ = 0 := by
  have hs := Equiv.sum_comp (Equiv.addRight (tick c)) (phase x y x' y')
  simp only [Equiv.coe_addRight] at hs
  simp_rw [phase_shift, ← Finset.sum_mul] at hs
  have h0 : (∑ θ, phase x y x' y' θ) *
      ((star (bump x c) * bump y c * bump x' c * star (bump y' c)) - 1) = 0 := by
    rw [mul_sub, hs, mul_one, sub_self]
  rcases mul_eq_zero.mp h0 with h | h
  · exact h
  · exact absurd (sub_eq_zero.mp h) hu

theorem phase_sum_zero {x y x' y' : Fin q} (h : ¬((x = x' ∧ y = y') ∨ (x = y ∧ x' = y'))) :
    ∑ θ, phase x y x' y' θ = 0 := by
  have hsI : star Complex.I = -Complex.I := by rw [Complex.star_def, Complex.conj_I]
  by_cases hxx : x = x'
  · have hyy : y' ≠ y := fun e => h (Or.inl ⟨hxx, e.symm⟩)
    apply sum_zero_of_shift x y x' y' y
    by_cases hxy : x = y
    · have hxy' : x' = y := hxx ▸ hxy
      simp [bump, hxy, hxy', hyy, hsI, Complex.ext_iff]
    · have hxy' : x' ≠ y := hxx ▸ hxy
      simp [bump, hxy, hxy', hyy, hsI, Complex.ext_iff]
  · by_cases hxy : x = y
    · have hxy' : x' ≠ y' := fun e => h (Or.inr ⟨hxy, e⟩)
      apply sum_zero_of_shift x y x' y' x'
      have h1 : y ≠ x' := hxy ▸ hxx
      simp [bump, hxx, h1, Ne.symm hxy', hsI, Complex.ext_iff]
    · apply sum_zero_of_shift x y x' y' x
      have h1 : y ≠ x := Ne.symm hxy
      have h2 : x' ≠ x := Ne.symm hxx
      by_cases h3 : y' = x
      · simp [bump, h1, h2, h3, hsI, Complex.ext_iff] <;> norm_num
      · simp [bump, h1, h2, h3, hsI, Complex.ext_iff] <;> norm_num

theorem phase_pair {x y x' y' : Fin q} (h : (x = x' ∧ y = y') ∨ (x = y ∧ x' = y'))
    (θ : Fin q → Fin 4) : phase x y x' y' θ = 1 := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · calc phase x y x y θ = (star (chi (θ x)) * chi (θ x)) * (chi (θ y) * star (chi (θ y))) := by
          simp only [phase]; ring
      _ = 1 := by rw [star_chi_mul, chi_mul_star, one_mul]
  · calc phase x x x' x' θ = (star (chi (θ x)) * chi (θ x)) * (chi (θ x') * star (chi (θ x'))) := by
          simp only [phase]; ring
      _ = 1 := by rw [star_chi_mul, chi_mul_star, one_mul]

def fourMatch (x y x' y' : Fin q) (m : Fin q) : ℂ :=
  star (four q m x) * four q m y * four q m x' * star (four q m y')

theorem four_mul_star (hq : 0 < q) (m x : Fin q) : four q m x * star (four q m x) = 1 := by
  rw [mul_comm, star_four_mul hq]

theorem fourMatch_pair (hq : 0 < q) {x y x' y' : Fin q}
    (h : (x = x' ∧ y = y') ∨ (x = y ∧ x' = y')) (m : Fin q) : fourMatch x y x' y' m = 1 := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · calc fourMatch x y x y m = (star (four q m x) * four q m x) * (four q m y * star (four q m y)) := by
          simp only [fourMatch]; ring
      _ = 1 := by rw [star_four_mul hq, four_mul_star hq, one_mul]
  · calc fourMatch x x x' x' m = (star (four q m x) * four q m x) * (four q m x' * star (four q m x')) := by
          simp only [fourMatch]; ring
      _ = 1 := by rw [star_four_mul hq, four_mul_star hq, one_mul]

def tensorMatch (b : Choice q) (x y x' y' : Fin q) : ℂ :=
  ∑ m, star (vec b m x) * vec b m y * vec b m x' * star (vec b m y')

theorem match_some (θ : Fin q → Fin 4) (x y x' y' : Fin q) :
    tensorMatch (some θ) x y x' y' =
      ((((Real.sqrt q)⁻¹ : ℝ) : ℂ) * (((Real.sqrt q)⁻¹ : ℝ) : ℂ)) ^ 2 * phase x y x' y' θ *
        ∑ m, fourMatch x y x' y' m := by
  simp only [tensorMatch, vec, fourMatch, phase, Finset.mul_sum, star_mul', Complex.star_def,
    Complex.conj_ofReal]
  refine Finset.sum_congr rfl fun m _ => by ring

theorem match_none (x y x' y' : Fin q) :
    tensorMatch (q := q) none x y x' y' = if x = y ∧ x = x' ∧ x = y' then 1 else 0 := by
  simp only [tensorMatch, vec]
  rw [Finset.sum_eq_single x]
  · by_cases h1 : x = y
    · subst h1
      by_cases h2 : x = x'
      · subst h2
        by_cases h3 : x = y'
        · subst h3; simp
        · simp [h3]
      · simp [h2]
    · simp [h1]
  · intro m _ hm; simp [hm]
  · simp

/-- The second-moment identity of the weighted family. -/
theorem design (hq : 0 < q) (x y x' y' : Fin q) :
    ∑ b, (weight q b : ℂ) * tensorMatch b x y x' y' =
      ((((q:ℝ) + 1)⁻¹ : ℝ) : ℂ) *
        ((if x = y ∧ x' = y' then 1 else 0) + (if x = x' ∧ y = y' then 1 else 0)) := by
  rw [Fintype.sum_option]
  have hsome : ∑ θ : Fin q → Fin 4, (weight q (some θ) : ℂ) * tensorMatch (some θ) x y x' y' =
      ((((q:ℝ) + 1)⁻¹ : ℝ) : ℂ) * (if (x = x' ∧ y = y') ∨ (x = y ∧ x' = y') then 1 else 0) := by
    simp_rw [match_some, real_sq_inv hq]
    simp only [weight]
    have hf (θ : Fin q → Fin 4) :
        (((q : ℝ) / (((q : ℝ) + 1) * 4 ^ q) : ℝ) : ℂ) *
          (((q : ℂ)⁻¹) ^ 2 * phase x y x' y' θ * ∑ m, fourMatch x y x' y' m) =
        ((((q : ℝ) / (((q : ℝ) + 1) * 4 ^ q) : ℝ) : ℂ) * ((q : ℂ)⁻¹) ^ 2 *
          ∑ m, fourMatch x y x' y' m) * phase x y x' y' θ := by ring
    simp_rw [hf]
    rw [← Finset.mul_sum]
    split
    · rename_i hp
      simp_rw [phase_pair hp, fourMatch_pair hq hp]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
      have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
      have h4 : (4 : ℂ) ^ q ≠ 0 := pow_ne_zero _ (by norm_num)
      have h1 : (q : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero q)
      push_cast
      field_simp
    · rename_i hp
      rw [phase_sum_zero hp]
      simp
  rw [hsome, match_none]
  simp only [weight]
  rw [← mul_add]
  congr 1
  by_cases h1 : x = y <;> by_cases h2 : x = x' <;> by_cases h3 : x = y' <;> by_cases h4 : y = y' <;>
    by_cases h5 : x' = y' <;> simp_all <;> norm_num

end Barrier.Bell
