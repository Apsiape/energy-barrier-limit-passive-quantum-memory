import Barrier.StripLambda

/-! `StripInterpolation` (the single-operator interpolation of Lemma 4.4): optimize the scale in
`strip_lambda` and bound the middle-line L¹ integral by the weighted L² integral. -/

noncomputable section
open Matrix TwoD MeasureTheory Complex Filter Topology
open scoped Matrix.Norms.L2Operator ComplexOrder
namespace Barrier.Production
open Schatten
set_option linter.unusedSectionVars false

theorem exp_abs_integrable : Integrable (fun y : ℝ => Real.exp (-(3 * Real.pi) * |y|)) := by
  refine integrable_inv_one_add_sq.mono' (by fun_prop) (Eventually.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  have hx : 0 ≤ 3 * Real.pi * |y| := by positivity
  have h1 := Real.quadratic_le_exp_of_nonneg hx
  have h2 : 1 + y^2 ≤ Real.exp (3 * Real.pi * |y|) := by
    have : y^2 ≤ (3 * Real.pi * |y|)^2 / 2 := by
      rw [mul_pow, mul_pow, sq_abs]
      have hpi : (2:ℝ) ≤ 3^2 * Real.pi^2 := by nlinarith [Real.pi_gt_three]
      nlinarith [mul_le_mul_of_nonneg_right hpi (sq_nonneg y)]
    linarith
  rw [show -(3 * Real.pi) * |y| = -(3 * Real.pi * |y|) by ring, Real.exp_neg]
  exact inv_anti₀ (by positivity) h2

theorem gauss_shift_integrable :
    Integrable (fun y : ℝ => Real.exp (-2 * y^2 + 3 * Real.pi * |y|)) := by
  refine ((integrable_exp_neg_mul_sq (b := 1) one_pos).const_mul
    (Real.exp ((3 * Real.pi)^2 / 4))).mono' (by fun_prop) (Eventually.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith [sq_nonneg (|y| - 3 * Real.pi / 2), sq_abs y]

/-- Cauchy–Schwarz through the inequality 2xy ≤ t x² + y²/t. -/
theorem line_cs {h : ℝ → ℝ} (h0 : ∀ y, 0 ≤ h y) (hc : Continuous h)
    (hb : Integrable (fun y => Real.exp (-(3 * Real.pi) * |y|) * h y ^ 2))
    (hj : Integrable (fun y => Real.exp (-y^2) * h y)) :
    ∫ y, Real.exp (-y^2) * h y ≤
      Real.sqrt (∫ y, Real.exp (-2 * y^2 + 3 * Real.pi * |y|)) *
        Real.sqrt (∫ y, Real.exp (-(3 * Real.pi) * |y|) * h y ^ 2) := by
  set G2 := ∫ y, Real.exp (-2 * y^2 + 3 * Real.pi * |y|)
  set B := ∫ y, Real.exp (-(3 * Real.pi) * |y|) * h y ^ 2
  have hG2 : 0 ≤ G2 := integral_nonneg fun y => (Real.exp_pos _).le
  have hB : 0 ≤ B := integral_nonneg fun y => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  have key : ∀ t : ℝ, 0 < t → ∫ y, Real.exp (-y^2) * h y ≤ t / 2 * G2 + B / (2 * t) := by
    intro t ht
    have hp : ∀ y, Real.exp (-y^2) * h y ≤ t / 2 * Real.exp (-2 * y^2 + 3 * Real.pi * |y|) +
        1 / (2 * t) * (Real.exp (-(3 * Real.pi) * |y|) * h y ^ 2) := by
      intro y
      set u := Real.exp (-y^2 + 3 * Real.pi * |y| / 2)
      set v := Real.exp (-(3 * Real.pi) * |y| / 2) * h y
      have e1 : Real.exp (-y^2) * h y = u * v := by
        simp only [u, v, ← mul_assoc, ← Real.exp_add]; ring_nf
      have e2 : Real.exp (-2 * y^2 + 3 * Real.pi * |y|) = u^2 := by
        simp only [u, sq, ← Real.exp_add]; ring_nf
      have e3 : Real.exp (-(3 * Real.pi) * |y|) * h y ^ 2 = v^2 := by
        simp only [v]; rw [mul_pow, sq (Real.exp _), ← Real.exp_add]; ring_nf
      rw [e1, e2, e3]
      have : 0 ≤ (t * u - v)^2 := sq_nonneg _
      have h2 : u * v ≤ t / 2 * u^2 + v^2 / (2 * t) := by
        have e4 : t / 2 * u^2 + v^2 / (2 * t) - u * v = (t * u - v)^2 / (2 * t) := by
          field_simp; ring
        have e5 : 0 ≤ (t * u - v)^2 / (2 * t) := by positivity
        linarith
      linarith [show v^2 / (2 * t) = 1 / (2 * t) * v^2 by ring]
    calc ∫ y, Real.exp (-y^2) * h y ≤ ∫ y, (t / 2 * Real.exp (-2 * y^2 + 3 * Real.pi * |y|) +
          1 / (2 * t) * (Real.exp (-(3 * Real.pi) * |y|) * h y ^ 2)) :=
          integral_mono hj ((gauss_shift_integrable.const_mul _).add (hb.const_mul _)) hp
      _ = t / 2 * G2 + B / (2 * t) := by
          rw [integral_add (gauss_shift_integrable.const_mul _) (hb.const_mul _),
            integral_const_mul, integral_const_mul]
          ring
  rw [← Real.sqrt_mul hG2]
  have hG2pos : 0 < G2 := by
    apply integral_pos_iff_support_of_nonneg (fun y => (Real.exp_pos _).le) gauss_shift_integrable
      |>.mpr
    simp [Function.support]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set r := Real.sqrt (G2 * B) + ε
  have hr : 0 < r := by positivity
  have ht := key (r / G2) (div_pos hr hG2pos)
  have e : r / G2 / 2 * G2 + B / (2 * (r / G2)) = r / 2 + G2 * B / (2 * r) := by
    field_simp
  rw [e] at ht
  have hsq : G2 * B ≤ r^2 := by
    have := Real.sq_sqrt (mul_nonneg hG2 hB)
    nlinarith [Real.sqrt_nonneg (G2 * B)]
  have : G2 * B / (2 * r) ≤ r / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  linarith

theorem edge_eq (y : ℝ) : edgePoint y = ((1/2 : ℝ) : ℂ) + y * I := by
  apply Complex.ext <;> simp [edgePoint]

/-- Lemma 4.4, second part, for a single operator. -/
theorem strip_interpolation : StripInterpolation := by
  intro s hs0 hs'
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
  refine ⟨Kc^2 * G^(4*s) + 1, by positivity, ?_⟩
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

end Barrier.Production
