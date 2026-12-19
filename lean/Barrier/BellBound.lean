import Barrier.BellMeasure
import Barrier.Secret

/-! §17, joint Bell advantage: for each δ > 0 one linear coefficient, uniform over systems,
dilations and k ≥ 1. The Haar-random basis of the printed proof is replaced by the finite
weighted family of `BellDesign`, which has the same second moment. -/

noncomputable section
open Matrix TwoD
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
namespace Barrier.Bell
set_option linter.unusedSectionVars false

variable {q n : ℕ}

theorem bell_state (hq : 0 < q) : State (bellQ q) := by
  let B : Matrix Unit (Fin q × Fin q) ℂ := Matrix.of fun _ i => if i.1 = i.2 then 1 else 0
  have he : bellQ q = (((q : ℝ)⁻¹ : ℝ) : ℂ) • (Bᴴ * B) := by
    ext i j
    simp only [bellQ, B, Matrix.smul_apply, Matrix.mul_apply, conjTranspose_apply,
      Matrix.of_apply, Fintype.univ_unit, Finset.sum_singleton, smul_eq_mul]
    by_cases hi : i.1 = i.2 <;> by_cases hj : j.1 = j.2 <;> simp [hi, hj]
  refine ⟨?_, ?_⟩
  · rw [he]
    exact (posSemidef_conjTranspose_mul_self B).smul
      (Complex.zero_le_real.mpr (inv_nonneg.mpr (Nat.cast_nonneg q)))
  · simp only [bellQ, Matrix.trace, Matrix.diag, Matrix.of_apply, Fintype.sum_prod_type,
      and_self]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hq.ne')

theorem bell_trace (X : Op (Fin q × Fin q)) :
    trace (bellQ q * X) = (q : ℂ)⁻¹ * ∑ a, ∑ b, X (b, b) (a, a) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, bellQ, Matrix.of_apply,
    Fintype.sum_prod_type, ite_and, ite_mul, zero_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp

variable {S E : Type} [Fintype S] [Fintype E] [DecidableEq S] [DecidableEq E]

theorem leftTwo_output {A : Type} [Fintype A] [DecidableEq A] {P : SuperC S}
    {V : Matrix (S × E) S ℂ} (hv : IsDilation P V) (ρ : Op (A × S)) :
    leftTwo (output V ρ) = extend P ρ := by
  ext ⟨i, a⟩ ⟨j, b⟩
  exact congrArg (fun X => X a b) (hv.2 (block ρ i j))

theorem swap_in {α β γ M : Type*} [Fintype α] [Fintype β] [Fintype γ] [AddCommMonoid M]
    (f : α → β → γ → M) : ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ a, ∑ b, f a b c := by
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm]
  exact Finset.sum_comm

theorem quad_eq {ι : Type} [Fintype ι] (X : Op ι) (u : ι → ℂ) :
    quad X u = star u ⬝ᵥ (X *ᵥ u) := by
  simp only [quad, dotProduct, mulVec, Finset.mul_sum, Pi.star_apply, mul_assoc]

theorem quad_nonneg {ι : Type} [Fintype ι] {X : Op ι} (h : X.PosSemidef) (u : ι → ℂ) :
    0 ≤ quad X u := by
  rw [quad_eq]; exact h.dotProduct_mulVec_nonneg u

theorem quad_sum_trace (hq : 0 < q) (b : Choice q) (X : Op (Fin q)) :
    ∑ m, quad X (vec b m) = trace X := by
  simp only [quad]
  rw [rot3]
  simp only [Matrix.trace, Matrix.diag]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h : ∀ x', ∑ m, star (vec b m x) * X x x' * vec b m x' =
      X x x' * (if x = x' then 1 else 0) := by
    intro x'
    rw [← vec_complete' hq b x x', Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => by ring
  simp_rw [h]
  simp

theorem sig_psd {W : Op (Tri q n)} (h : State W) (z : Fin n) : (sig W z).PosSemidef := by
  have e : sig W z = (leftTwo W).submatrix (fun x => (x, z)) (fun x => (x, z)) := by
    ext x x'
    simp [sig, leftTwo, dropR]
  rw [e]
  exact h.pair.1.submatrix _

theorem tau_psd {W : Op (Tri q n)} (h : State W) (z : Fin n) : (tau W z).PosSemidef := by
  have e : tau W z = (dropL W).submatrix (fun s => (z, s)) (fun s => (z, s)) := by
    ext s t
    simp [tau, dropL]
  rw [e]
  exact h.right.1.submatrix _

theorem match_pos {B : Type*} [Fintype B] (w : B → ℝ) (hw : ∀ b, 0 ≤ w b)
    (p : B → Tri q n → ℝ) (hp : ∀ b i, 0 ≤ p b i)
    (hA : 0 < ∑ b, w b * ∑ m, ∑ z, p b (m, z, m)) :
    0 < ∑ b, w b * ∑ m, ∑ z, prodLaw (p b) m z m := by
  have hnn : ∀ b, 0 ≤ w b * ∑ m, ∑ z, prodLaw (p b) m z m := fun b =>
    mul_nonneg (hw b) (Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun z _ =>
      prodLaw_nonneg (p b) (hp b) m z m)
  rcases (Finset.sum_nonneg fun b _ => hnn b).eq_or_lt with h | h
  · exfalso
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => hnn b).mp h.symm
    have hz : ∑ b, w b * ∑ m, ∑ z, p b (m, z, m) = 0 := by
      refine Finset.sum_eq_zero fun b _ => ?_
      rcases mul_eq_zero.mp (h0 b (Finset.mem_univ b)) with hb | hb
      · rw [hb, zero_mul]
      · have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun m _ => Finset.sum_nonneg fun z _ =>
          prodLaw_nonneg (p b) (hp b) m z m)).mp hb
        refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun z _ => ?_)
        have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun z _ =>
          prodLaw_nonneg (p b) (hp b) m z m)).mp (h1 m (Finset.mem_univ m))
        exact prodLaw_zero (p b) (hp b) m z m (h2 z (Finset.mem_univ z))
    linarith
  · exact h

/-- The product weight of the match event at one middle value. -/
theorem product_bound (hq : 0 < q) {W : Op (Tri q n)} (hW : State W) (z : Fin n) :
    ∑ b, weight q b * ∑ m, prodLaw (fun i => (prob b W i).re) m z m ≤
      2 * ((q : ℝ) + 1)⁻¹ * (trace (sig W z)).re := by
  set r := (trace (sig W z)).re
  set p : Choice q → Tri q n → ℝ := fun b i => (prob b W i).re
  have hs0 := (sig_psd hW z).trace_nonneg
  have hr0 : 0 ≤ r := (Complex.nonneg_iff.mp hs0).1
  have htr : trace (sig W z) = (r : ℂ) := by
    apply Complex.ext
    · simp [r]
    · simpa using (Complex.nonneg_iff.mp hs0).2.symm
  have hpZ : ∀ b, pZ (p b) z = r := by
    intro b
    have e : pZ (p b) z = (∑ m, ∑ v, prob b W (m, z, v)).re := by
      simp [pZ, pMZ, p, Complex.re_sum]
    rw [e, Finset.sum_congr rfl fun m _ => row_prob hq b W m z, quad_sum_trace hq]
  have hprod : ∀ b m, pMZ (p b) m z * pZV (p b) z m =
      ((∑ v, prob b W (m, z, v)) * (∑ m', prob b W (m', z, m))).re := by
    intro b m
    have hrow : 0 ≤ ∑ v, prob b W (m, z, v) := by
      rw [row_prob hq]; exact quad_nonneg (sig_psd hW z) _
    rw [Complex.mul_re, (Complex.nonneg_iff.mp hrow).2.symm, zero_mul, sub_zero]
    simp [pMZ, pZV, p, Complex.re_sum]
  have hsum : ∑ b, weight q b * ∑ m, prodLaw (p b) m z m =
      r⁻¹ * (∑ b, (weight q b : ℂ) * ∑ m, (∑ v, prob b W (m, z, v)) *
        (∑ m', prob b W (m', z, m))).re := by
    simp only [prodLaw, hpZ, hprod, div_eq_mul_inv, Complex.re_sum, Complex.re_ofReal_mul,
      Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun m _ =>
      Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x1 _ => by ring
  rw [hsum, pair_moment hq, trace_tau, htr, Complex.re_ofReal_mul, Complex.add_re]
  have hpair := psd_pair_le (sig_psd hW z) (tau_psd hW z)
  rw [trace_tau, htr] at hpair
  simp only [Complex.ofReal_re] at hpair
  have hsq : ((r : ℂ) * (r : ℂ)).re = r * r := by
    rw [← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hsq]
  have hc : 0 ≤ ((q : ℝ) + 1)⁻¹ := by positivity
  rcases hr0.eq_or_lt with h | h
  · rw [← h]; simp
  · have h1 : ((q : ℝ) + 1)⁻¹ * ((∑ x, ∑ x', sig W z x x' * tau W z x x').re + r * r) ≤
        ((q : ℝ) + 1)⁻¹ * (2 * (r * r)) :=
      mul_le_mul_of_nonneg_left (by linarith) hc
    calc r⁻¹ * (((q : ℝ) + 1)⁻¹ * ((∑ x, ∑ x', sig W z x x' * tau W z x x').re + r * r))
        ≤ r⁻¹ * (((q : ℝ) + 1)⁻¹ * (2 * (r * r))) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hr0)
      _ = 2 * ((q : ℝ) + 1)⁻¹ * r := by field_simp
/-- The measured quantities for one Bell test and one common measurement. -/
theorem bell_core (hq : 0 < q) {P : SuperC S} {V : Matrix (S × E) S ℂ} (hv : IsDilation P V)
    (enc : Channel (Fin q) S) (dec : Channel S (Fin q)) (Z : POVM E) {y : ℝ}
    (hZ : ∀ (R : Type) [Fintype R] [DecidableEq R] (ρ : Op (R × S)), State ρ →
      cmi (observe Z (output V ρ)) ≤ y) {δ : ℝ} (hδ : 0 < δ)
    (hF : (q : ℝ)⁻¹ + δ ≤ (trace (bellQ q * extend (dec.act ∘ P ∘ enc.act) (bellQ q))).re) :
    ∃ A C : ℝ, 0 < C ∧ C ≤ 2 * ((q : ℝ) + 1)⁻¹ ∧ ((q : ℝ) + 1)⁻¹ * (2 + q * δ) ≤ A ∧
      A ≤ 1 ∧ A * Real.log (A / C) - (A - C) ≤ y := by
  let ρ0 : Op (Fin q × S) := extend enc.act (bellQ q)
  have hρ0 : State ρ0 := (bell_state hq).channel enc
  let ω := observe Z (output V ρ0)
  have hω : State ω := (hρ0.extend_iso hv.1).observed Z
  have hy0 : cmi ω ≤ y := hZ _ ρ0 hρ0
  let W := Uniform.pass dec ω
  have hW : State W := Uniform.pass_state dec hω
  have hWy : cmi W ≤ y := (Uniform.pass_cmi dec hω).trans hy0
  have hdω : ∀ a a' i j u u', i ≠ j → ω (a, i, u) (a', j, u') = 0 := by
    intro a a' i j u u' hij
    simp [ω, observe, hij]
  have hd := Uniform.pass_diagonal dec hdω
  let p : Choice q → Tri q Z.count → ℝ := fun b i => (prob b W i).re
  have hmeas (b : Choice q) : State (diagonal (prob b W)) :=
    measured_diag hq b hd ▸ Barrier.Bell.State.measured hW hq b
  have hcmi (b : Choice q) : cmiC (p b) ≤ y := by
    rw [← cmi_diagonal (hmeas b), ← measured_diag hq b hd]
    exact (cmi_measured hW hq b).trans hWy
  have hp (b : Choice q) (i : Tri q Z.count) : 0 ≤ p b i :=
    (Complex.nonneg_iff.mp (posSemidef_diagonal_iff.mp (hmeas b).1 i)).1
  have hp1 (b : Choice q) : ∑ m, ∑ z, ∑ v, p b (m, z, v) = 1 := by
    have h := congrArg Complex.re (hmeas b).2
    rw [trace_diagonal, Complex.re_sum] at h
    simpa [p, Fintype.sum_prod_type] using h
  have havg := classical_avg (weight q) (weight_nonneg q) weight_sum p hp hp1
  have hyw : ∑ b, weight q b * cmiC (p b) ≤ y := by
    calc ∑ b, weight q b * cmiC (p b) ≤ ∑ b, weight q b * y :=
          Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hcmi b) (weight_nonneg q b)
      _ = y := by rw [← Finset.sum_mul, weight_sum, one_mul]
  have hX : ends W = extend (dec.act ∘ P ∘ enc.act) (bellQ q) := by
    rw [Uniform.pass_ends, observe_forget, leftTwo_output hv]
    rfl
  have hFb : (q : ℝ)⁻¹ + δ ≤ (trace (bellQ q * ends W)).re := by
    rw [hX]; exact hF
  have hAeq : ∑ b, weight q b * ∑ m, ∑ z, p b (m, z, m) =
      ((q : ℝ) + 1)⁻¹ * ((q : ℝ) * (trace (bellQ q * ends W)).re + 1) := by
    have e1 : ∑ b, weight q b * ∑ m, ∑ z, p b (m, z, m) =
        (∑ z, ∑ b, (weight q b : ℂ) * ∑ m, prob b W (m, z, m)).re := by
      simp only [Complex.re_sum, Complex.re_ofReal_mul, p, Finset.mul_sum]
      exact swap_in (fun b m z => weight q b * (prob b W (m, z, m)).re)
    rw [e1]
    simp_rw [match_moment hq]
    rw [← Finset.mul_sum, Complex.re_ofReal_mul, Finset.sum_add_distrib, Complex.add_re]
    congr 1
    have e2 : (∑ z, ∑ x, ∑ s, W (x, z, s) (x, z, s)) = trace W := by
      simp only [Matrix.trace, Matrix.diag, Fintype.sum_prod_type]
      exact Finset.sum_comm
    have e3 : (∑ z, ∑ x, ∑ x', W (x, z, x) (x', z, x')) =
        (q : ℂ) * trace (bellQ q * ends W) := by
      rw [bell_trace, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hq.ne'), one_mul]
      rw [rot3]
      rw [Finset.sum_comm]
      simp [ends]
    rw [e2, e3, hW.2, Complex.one_re, ← Complex.ofReal_natCast, Complex.re_ofReal_mul]
  have hA_lb : ((q : ℝ) + 1)⁻¹ * (2 + q * δ) ≤ ∑ b, weight q b * ∑ m, ∑ z, p b (m, z, m) := by
    rw [hAeq]
    have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
    have h1 : (q : ℝ) * ((q : ℝ)⁻¹ + δ) ≤ (q : ℝ) * (trace (bellQ q * ends W)).re :=
      mul_le_mul_of_nonneg_left hFb hq0.le
    rw [mul_add, mul_inv_cancel₀ hq0.ne'] at h1
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hA1 : ∑ b, weight q b * ∑ m, ∑ z, p b (m, z, m) ≤ 1 := by
    calc ∑ b, weight q b * ∑ m, ∑ z, p b (m, z, m) ≤ ∑ b, weight q b * 1 := by
          refine Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_ (weight_nonneg q b)
          rw [← hp1 b]
          refine Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun z _ => ?_
          exact Finset.single_le_sum (f := fun v => p b (m, z, v)) (fun v _ => hp b _)
            (Finset.mem_univ m)
      _ = 1 := by rw [← Finset.sum_mul, weight_sum, one_mul]
  have hC_ub : ∑ b, weight q b * ∑ m, ∑ z, prodLaw (p b) m z m ≤ 2 * ((q : ℝ) + 1)⁻¹ := by
    have e1 : ∑ b, weight q b * ∑ m, ∑ z, prodLaw (p b) m z m =
        ∑ z, ∑ b, weight q b * ∑ m, prodLaw (p b) m z m := by
      simp only [Finset.mul_sum]
      exact swap_in (fun b m z => weight q b * prodLaw (p b) m z m)
    rw [e1]
    calc ∑ z, ∑ b, weight q b * ∑ m, prodLaw (p b) m z m ≤
        ∑ z, 2 * ((q : ℝ) + 1)⁻¹ * (trace (sig W z)).re :=
          Finset.sum_le_sum fun z _ => product_bound hq hW z
      _ = 2 * ((q : ℝ) + 1)⁻¹ * (∑ z, trace (sig W z)).re := by
          rw [← Finset.mul_sum, Complex.re_sum]
      _ = 2 * ((q : ℝ) + 1)⁻¹ := by
          have e2 : (∑ z, trace (sig W z)) = trace W := by
            simp only [Matrix.trace, Matrix.diag, sig, Matrix.of_apply, Fintype.sum_prod_type]
            exact Finset.sum_comm
          rw [e2, hW.2, Complex.one_re, mul_one]
  have hApos : 0 < ∑ b, weight q b * ∑ m, ∑ z, p b (m, z, m) :=
    lt_of_lt_of_le (by positivity) hA_lb
  exact ⟨_, _, match_pos (weight q) (weight_nonneg q) p hp hApos, hC_ub, hA_lb, hA1,
    havg.trans hyw⟩

theorem bell_lower : BellLower := by
  intro δ hδ
  obtain ⟨a, ha, hsc⟩ := bell_scalar hδ
  refine ⟨a, ha, ?_⟩
  intro S E _ _ _ _ P V hv k hk htest y hy
  obtain ⟨enc, dec, hF⟩ := htest
  obtain ⟨Z, hZ⟩ := hy
  have hq : 0 < 2 ^ k := by positivity
  obtain ⟨A, C, hC, hCu, hAl, hA1, hy'⟩ := bell_core hq hv enc dec Z hZ hδ hF
  have hQ : (((2 ^ k : ℕ)) : ℝ) = (2 : ℝ) ^ k := by push_cast; rfl
  rw [hQ] at hCu hAl
  have hQ2 : (2 : ℝ) ≤ 2 ^ k := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
  have hgap : 2 * δ / 3 ≤ A - C := by
    have h1 : ((2 : ℝ) ^ k + 1)⁻¹ * (2 + 2 ^ k * δ) - 2 * ((2 : ℝ) ^ k + 1)⁻¹ =
        (2 : ℝ) ^ k / ((2 : ℝ) ^ k + 1) * δ := by field_simp; ring
    have h2 : 2 / 3 ≤ (2 : ℝ) ^ k / ((2 : ℝ) ^ k + 1) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
    nlinarith
  have hC2 : C ≤ 2 / (2 ^ k + 1) := by
    have : 2 * ((2 : ℝ) ^ k + 1)⁻¹ = 2 / (2 ^ k + 1) := by ring
    linarith
  exact hsc k hk A C y hC (by linarith) hA1 hC2 hgap hy'

end Barrier.Bell

namespace Barrier

/-- Theorem B follows from Theorem A and the no-reserve record estimate of §16. -/
theorem theoremB_of_high (ha : TheoremA_statement) (hr : HighRecords) : TheoremB_statement :=
  theoremB_of_bell_and_records ha hr Bell.bell_lower

end Barrier
