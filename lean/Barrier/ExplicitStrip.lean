import Barrier.RemoveLemma

/-! The single-operator strip interpolation of Lemma 4.4 with its constant written out
(`stripC s`, the constant chosen in `strip_interpolation`), and the bound
stripC s ≤ stripK / s² for 0 < s ≤ 1/4, polynomial in p = 1/s. -/

noncomputable section
open Matrix TwoD MeasureTheory Complex Filter Topology
open scoped Matrix.Norms.L2Operator ComplexOrder
namespace Barrier.Production
open Schatten
set_option linter.unusedSectionVars false

/-- The strip interpolation at one s with a given constant. -/
def StripAt (s C : ℝ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (K σ A : Op ι), K.IsHermitian → σ.PosDef →
    Schatten.sn (1/s) (errW K σ (s : ℂ) A) ^ 2 ≤
      C * ‖A‖ ^ (2 - 4*s) * (∫ y, Real.exp (-(3 * Real.pi) * |y|) *
        (trace ((errW K σ (edgePoint y) A)ᴴ * errW K σ (edgePoint y) A)).re) ^ (2*s)

/-- The Gaussian constant of the middle-line Cauchy–Schwarz step. -/
def stripG : ℝ := Real.sqrt (∫ y, Real.exp (-2 * y^2 + 3 * Real.pi * |y|))

/-- The constant of the strip interpolation at s. -/
def stripC (s : ℝ) : ℝ :=
  (((1/s) * (2 * Real.sqrt Real.pi) + (1/(1/2 - s)) * Real.exp (1/4)) /
    (2 * Real.pi * Real.exp (s^2))) ^ 2 * stripG ^ (4*s) + 1

/-- The strip interpolation with the explicit constant. -/
theorem strip_explicit {s : ℝ} (hs0 : 0 < s) (hs' : s < 1/2) : StripAt s (stripC s) := by
  set P := 2 * Real.pi * Real.exp (s^2) with hP
  set Q1 := (1/s) * (2 * Real.sqrt Real.pi) with hQ1
  set Q2 := (1/(1/2 - s)) * Real.exp (1/4) with hQ2
  set G := Real.sqrt (∫ y, Real.exp (-2 * y^2 + 3 * Real.pi * |y|)) with hG
  have hPpos : 0 < P := by positivity
  have hQ1 : 0 ≤ Q1 := by positivity
  have hQ2' : 0 ≤ Q2 := by
    have : 0 < 1/2 - s := by linarith
    positivity
  set Kc := (Q1 + Q2) / P
  have hKc : 0 ≤ Kc := by positivity
  show StripAt s (Kc^2 * G^(4*s) + 1)
  intro ι _ _ K σ A hk hσ
  set B := ∫ y, Real.exp (-(3 * Real.pi) * |y|) *
    (trace ((errW K σ (edgePoint y) A)ᴴ * errW K σ (edgePoint y) A)).re with hBdef
  have hB : 0 ≤ B := integral_nonneg fun y => mul_nonneg (Real.exp_pos _).le
    (Example.hsSq_nonneg _)
  have hR0 : 0 ≤ (Kc^2 * G^(4*s) + 1) * ‖A‖ ^ (2 - 4*s) * B ^ (2*s) := by positivity
  rcases isEmpty_or_nonempty ι with hι | hι
  · have hz : Schatten.sn (1/s) (errW K σ (s : ℂ) A) = 0 := by
      unfold Schatten.sn
      rw [Finset.univ_eq_empty, Finset.sum_empty]
      exact Real.zero_rpow (by field_simp; exact hs0.ne')
    rw [hz]
    simpa using hR0
  set S := Schatten.sn (1/s) (errW K σ (s : ℂ) A)
  set a := ‖A‖
  let h : ℝ → ℝ := fun y => hs (errW K σ ((1/2 : ℝ) + y * I) A)
  set J := ∫ y, Real.exp (-y^2) * h y with hJdef
  have hS0 : 0 ≤ S := Schatten.nonneg _ _
  have ha0 : 0 ≤ a := norm_nonneg _
  have hJ0 : 0 ≤ J := integral_nonneg fun y => mul_nonneg (Real.exp_pos _).le (Example.hs_nn _)
  -- the scale inequality
  have hlam : ∀ lam : ℝ, 0 < lam → S ≤ lam ^ (2*s) * (Q1 * a + Q2 * J / lam) / P := by
    intro lam hl
    have h1 := strip_lambda hs0 hs' hk hσ A hl
    have e1 : Real.exp (s^2 - 2 * s * Real.log lam) = Real.exp (s^2) * (lam ^ (2*s))⁻¹ := by
      rw [Real.exp_sub, Real.rpow_def_of_pos hl, div_eq_mul_inv]
      congr 2; ring_nf
    have e2 : Real.exp (1/4 - Real.log lam) = Real.exp (1/4) / lam := by
      rw [Real.exp_sub, Real.exp_log hl]
    rw [e1, e2] at h1
    have hl2 : 0 < lam ^ (2*s) := Real.rpow_pos_of_pos hl _
    rw [le_div_iff₀ hPpos]
    have : P * S * (lam ^ (2*s))⁻¹ ≤ Q1 * a + Q2 * J / lam := by
      simp only [P, Q1, Q2]
      calc 2 * Real.pi * Real.exp (s^2) * S * (lam ^ (2*s))⁻¹ =
          2 * Real.pi * (Real.exp (s^2) * (lam ^ (2*s))⁻¹ * S) := by ring
        _ ≤ _ := h1
        _ = _ := by ring
    calc S * P = (P * S * (lam ^ (2*s))⁻¹) * lam ^ (2*s) := by
          rw [mul_assoc (P * S), inv_mul_cancel₀ hl2.ne', mul_one, mul_comm]
      _ ≤ (Q1 * a + Q2 * J / lam) * lam ^ (2*s) := mul_le_mul_of_nonneg_right this hl2.le
      _ = _ := by ring
  -- optimize the scale
  have hδ : ∀ δ : ℝ, 0 < δ → S ≤ Kc * (J + δ) ^ (2*s) * (a + δ) ^ (1 - 2*s) := by
    intro δ hd
    have hJd : 0 < J + δ := by linarith
    have had : 0 < a + δ := by linarith
    have h1 := hlam ((J + δ) / (a + δ)) (div_pos hJd had)
    have h2 : Q1 * a + Q2 * J / ((J + δ) / (a + δ)) ≤ (Q1 + Q2) * (a + δ) := by
      have e : Q2 * J / ((J + δ) / (a + δ)) = Q2 * (a + δ) * (J / (J + δ)) := by
        field_simp
      rw [e]
      have hf : J / (J + δ) ≤ 1 := (div_le_one hJd).mpr (by linarith)
      have : Q2 * (a + δ) * (J / (J + δ)) ≤ Q2 * (a + δ) :=
        mul_le_of_le_one_right (by positivity) hf
      nlinarith
    have hpow : ((J + δ) / (a + δ)) ^ (2*s) * (a + δ) = (J + δ) ^ (2*s) * (a + δ) ^ (1 - 2*s) := by
      rw [Real.div_rpow hJd.le had.le, Real.rpow_sub had, Real.rpow_one]
      field_simp
    calc S ≤ ((J + δ) / (a + δ)) ^ (2*s) * (Q1 * a + Q2 * J / ((J + δ) / (a + δ))) / P := h1
      _ ≤ ((J + δ) / (a + δ)) ^ (2*s) * ((Q1 + Q2) * (a + δ)) / P := by
          gcongr
      _ = Kc * (((J + δ) / (a + δ)) ^ (2*s) * (a + δ)) := by simp only [Kc]; ring
      _ = Kc * (J + δ) ^ (2*s) * (a + δ) ^ (1 - 2*s) := by rw [hpow]; ring
  have hcont : Continuous (fun δ : ℝ => Kc * (J + δ) ^ (2*s) * (a + δ) ^ (1 - 2*s)) := by
    refine (continuous_const.mul ?_).mul ?_
    · exact (continuous_const.add continuous_id).rpow_const fun _ => Or.inr (by linarith)
    · exact (continuous_const.add continuous_id).rpow_const fun _ => Or.inr (by linarith)
  have hS : S ≤ Kc * J ^ (2*s) * a ^ (1 - 2*s) := by
    have ht : Tendsto (fun δ : ℝ => Kc * (J + δ) ^ (2*s) * (a + δ) ^ (1 - 2*s)) (𝓝[>] 0)
        (𝓝 (Kc * (J + 0) ^ (2*s) * (a + 0) ^ (1 - 2*s))) :=
      tendsto_nhdsWithin_of_tendsto_nhds (hcont.tendsto 0)
    simp only [add_zero] at ht
    exact ge_of_tendsto ht (eventually_nhdsWithin_of_forall fun δ hd => hδ δ hd)
  -- the middle-line Cauchy–Schwarz
  obtain ⟨CE, hCE, hE⟩ := errW_strip (σ := σ) hk A
  have hhb : ∀ y, h y ≤ Fintype.card ι * CE := by
    intro y
    have hw : (((1/2 : ℝ) : ℂ) + y * I).re ∈ Set.Icc (0:ℝ) (1/2) := by simp
    exact (hs_le_card _).trans (mul_le_mul_of_nonneg_left (hE _ hw) (by positivity))
  have hhc : Continuous h :=
    Real.continuous_sqrt.comp (hsSq_continuous.comp ((errW_diff K σ A).continuous.comp
      (by fun_prop)))
  have hBi : Integrable (fun y => Real.exp (-(3 * Real.pi) * |y|) * h y ^ 2) := by
    refine (exp_abs_integrable.mul_const ((Fintype.card ι * CE)^2)).mono'
      ((by fun_prop : Continuous fun y : ℝ => Real.exp (-(3 * Real.pi) * |y|)).mul
        (hhc.pow 2)).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Example.hs_nn _) (hhb y) 2)
      (Real.exp_pos _).le
  have hJi : Integrable (fun y => Real.exp (-y^2) * h y) := by
    refine ((integrable_exp_neg_mul_sq (b := 1) one_pos).mul_const (Fintype.card ι * CE)).mono'
      ((by fun_prop : Continuous fun y : ℝ => Real.exp (-y^2)).mul hhc).aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Example.hs_nn _))]
    simp only [one_mul, neg_mul]
    exact mul_le_mul_of_nonneg_left (hhb y) (Real.exp_pos _).le
  have hBe : B = ∫ y, Real.exp (-(3 * Real.pi) * |y|) * h y ^ 2 := by
    rw [hBdef]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [h, Example.hs_sq, edge_eq]
    rfl
  have hJ : J ≤ G * Real.sqrt B := by
    rw [hBe]; exact line_cs (fun y => Example.hs_nn _) hhc hBi hJi
  -- assemble
  have hG0 : 0 ≤ G := Real.sqrt_nonneg _
  have hJp : J ^ (2*s) ≤ G ^ (2*s) * B ^ s := by
    calc J ^ (2*s) ≤ (G * Real.sqrt B) ^ (2*s) := Real.rpow_le_rpow hJ0 hJ (by linarith)
      _ = G ^ (2*s) * B ^ s := by
          rw [Real.mul_rpow hG0 (Real.sqrt_nonneg _), Real.sqrt_eq_rpow, ← Real.rpow_mul hB]
          ring_nf
  have hS2 : S ≤ Kc * G ^ (2*s) * B ^ s * a ^ (1 - 2*s) := by
    calc S ≤ Kc * J ^ (2*s) * a ^ (1 - 2*s) := hS
      _ ≤ Kc * (G ^ (2*s) * B ^ s) * a ^ (1 - 2*s) := by gcongr
      _ = _ := by ring
  have hsq : S ^ 2 ≤ (Kc * G ^ (2*s) * B ^ s * a ^ (1 - 2*s)) ^ 2 :=
    pow_le_pow_left₀ hS0 hS2 2
  have e : (Kc * G ^ (2*s) * B ^ s * a ^ (1 - 2*s)) ^ 2 =
      Kc^2 * G^(4*s) * a ^ (2 - 4*s) * B ^ (2*s) := by
    have p1 : (G ^ (2*s)) ^ 2 = G ^ (4*s) := by
      rw [← Real.rpow_mul_natCast hG0]; congr 1; push_cast; ring
    have p2 : (B ^ s) ^ 2 = B ^ (2*s) := by
      rw [← Real.rpow_mul_natCast hB]; congr 1; push_cast; ring
    have p3 : (a ^ (1 - 2*s)) ^ 2 = a ^ (2 - 4*s) := by
      rw [← Real.rpow_mul_natCast ha0]; congr 1; push_cast; ring
    rw [mul_pow, mul_pow, mul_pow, p1, p2, p3]
    ring
  rw [e] at hsq
  calc S ^ 2 ≤ Kc^2 * G^(4*s) * a ^ (2 - 4*s) * B ^ (2*s) := hsq
    _ ≤ (Kc^2 * G^(4*s) + 1) * a ^ (2 - 4*s) * B ^ (2*s) := by
        gcongr
        linarith

/-- A constant dominating stripC s · s² for 0 < s ≤ 1/4. -/
def stripK : ℝ := ((2 * Real.sqrt Real.pi + Real.exp (1/4)) / (2 * Real.pi)) ^ 2 * max 1 stripG + 1

theorem stripC_pos (s : ℝ) : 0 < stripC s := by
  unfold stripC
  have : 0 ≤ stripG := Real.sqrt_nonneg _
  positivity

/-- The strip constant is polynomial in p = 1/s. -/
theorem stripC_le {s : ℝ} (hs0 : 0 < s) (hs : s ≤ 1/4) : stripC s ≤ stripK / s ^ 2 := by
  have hG0 : 0 ≤ stripG := Real.sqrt_nonneg _
  have hGp : stripG ^ (4*s) ≤ max 1 stripG := by
    rcases le_total stripG 1 with h | h
    · exact (Real.rpow_le_one hG0 h (by linarith)).trans (le_max_left _ _)
    · exact ((Real.rpow_le_rpow_of_exponent_le h (by linarith : 4*s ≤ 1)).trans_eq
        (Real.rpow_one _)).trans (le_max_right _ _)
  set A0 := 2 * Real.sqrt Real.pi
  set E0 := Real.exp (1/4)
  have hA0 : 0 ≤ A0 := by positivity
  have hE0 : 0 ≤ E0 := (Real.exp_pos _).le
  have hs1 : 0 < 1/2 - s := by linarith
  have h1 : 1/(1/2 - s) ≤ 1/s := one_div_le_one_div_of_le hs0 (by linarith)
  have hinv : 0 < 1/s := by positivity
  have hnum : (1/s) * A0 + (1/(1/2 - s)) * E0 ≤ (A0 + E0) * (1/s) := by
    nlinarith [mul_le_mul_of_nonneg_right h1 hE0]
  have hden : 2 * Real.pi ≤ 2 * Real.pi * Real.exp (s^2) :=
    le_mul_of_one_le_right (by positivity) (Real.one_le_exp (sq_nonneg s))
  have hpi : 0 < 2 * Real.pi := by positivity
  have hnum0 : 0 ≤ (1/s) * A0 + (1/(1/2 - s)) * E0 := by positivity
  have hK : ((1/s) * A0 + (1/(1/2 - s)) * E0) / (2 * Real.pi * Real.exp (s^2)) ≤
      (A0 + E0) / (2 * Real.pi) * (1/s) := by
    rw [div_le_iff₀ (by positivity)]
    calc (1/s) * A0 + (1/(1/2 - s)) * E0 ≤ (A0 + E0) * (1/s) := hnum
      _ = (A0 + E0) / (2 * Real.pi) * (1/s) * (2 * Real.pi) := by field_simp
      _ ≤ _ := by gcongr
  have hK2 := pow_le_pow_left₀ (div_nonneg hnum0 (by positivity)) hK 2
  have hs2 : 1 ≤ (1/s) ^ 2 := one_le_pow₀ (by rw [le_div_iff₀ hs0]; linarith)
  have e : stripK / s ^ 2 = ((A0 + E0) / (2 * Real.pi)) ^ 2 * max 1 stripG * (1/s) ^ 2 +
      (1/s) ^ 2 := by
    unfold stripK
    field_simp
    simp only [A0, E0]
    ring
  rw [e]
  unfold stripC
  have hmax : 0 ≤ max 1 stripG := le_max_of_le_left zero_le_one
  calc ((1/s * A0 + 1/(1/2 - s) * E0) / (2 * Real.pi * Real.exp (s^2))) ^ 2 * stripG ^ (4*s) + 1
      ≤ ((A0 + E0) / (2 * Real.pi) * (1/s)) ^ 2 * max 1 stripG + (1/s) ^ 2 := by
        gcongr
    _ = _ := by ring

end Barrier.Production
