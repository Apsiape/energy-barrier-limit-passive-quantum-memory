import Barrier.LineCont

/-! Lemma 4.4 for one letter of the time filter, summed over labels and times. Jensen's
inequality for the concave power x^{2s} on the label law (a probability measure) and on
|t| ≤ 1 turns the pointwise interpolation into a bound by the 2s-th power of the triple lower
integral of `line_tests`. -/

noncomputable section
open Matrix MeasureTheory Filter Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder ENNReal
open TwoD TwoD.B
namespace Barrier.Production
set_option linter.unusedSectionVars false

/-- Jensen for x^{q}, 0 ≤ q ≤ 1, as Hölder with the constant 1. -/
theorem lintegral_rpow_jensen {α : Type} [MeasurableSpace α] (μ : Measure α) {g : α → ℝ≥0∞}
    (hg : AEMeasurable g μ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ∫⁻ a, g a ^ q ∂μ ≤ μ univ ^ (1 - q) * (∫⁻ a, g a ∂μ) ^ q := by
  have h := ENNReal.lintegral_mul_norm_pow_le (μ := μ) (f := fun _ => (1 : ℝ≥0∞)) (g := g)
    aemeasurable_const hg (p := 1 - q) (q := q) (by linarith) hq0 (by ring)
  simpa only [ENNReal.one_rpow, one_mul, lintegral_one] using h

theorem time_law_univ {b : ℝ} (hb : 0 < b) : labelLaw (.time b hb) univ = 1 := by
  simp only [labelLaw, Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Icc,
    smul_eq_mul]
  rw [show (1:ℝ) - -1 = 2 by norm_num, ENNReal.ofReal_ofNat,
    ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]

theorem Icc_univ : (volume.restrict (Icc (-1:ℝ) 1)) univ = 2 := by
  rw [Measure.restrict_apply_univ, Real.volume_Icc, show (1:ℝ) - -1 = 2 by norm_num,
    ENNReal.ofReal_ofNat]

/-- Lemma 4.4 for one letter of the time filter: the summed short-power errors over labels and
|t| ≤ 1 are bounded by C (e^{1/(64b)}‖letter‖)^{2−4s} times the 2s-th power of the triple
lower integral of `line_tests`, with C depending only on s. -/
theorem time_letter_jensen {s : ℝ} (hs0 : 0 < s) (hs : s < 1/2) : ∃ C : ℝ, 0 < C ∧
    ∀ (S : Type) [Fintype S] [DecidableEq S] (d : Sites S) (𝒜 : Type) [Fintype 𝒜]
      [DecidableEq 𝒜] [Nonempty 𝒜] (b : ℝ) (hb : 0 < b) (β : ℝ) (H : Alg d) (F : Tests d)
      (x : S) (j : Labels d x) (σ : Op (𝒜 × Config d)), (β • H).IsHermitian → σ.PosDef →
      ∫⁻ l, (∫⁻ t in Icc (-1:ℝ) 1, ENNReal.ofReal (Schatten.sn (1/s)
          (errW (withSystem 𝒜 (β • H)) σ (s : ℂ) (rotation (withSystem 𝒜 (β • H)) t
            (jointLetter (𝒜 := 𝒜) (.time b hb) β H F x j l))) ^ 2)) ∂labelLaw (.time b hb) ≤
        ENNReal.ofReal (C * (Real.exp (1 / (64 * b)) * ‖letter F x j‖) ^ (2 - 4*s)) *
          (∫⁻ l, (∫⁻ t in Icc (-1:ℝ) 1, ∫⁻ y, ENNReal.ofReal (Real.exp (-(3 * Real.pi) * |y|) *
            errSq (withSystem 𝒜 (β • H)) σ (jointLetter (𝒜 := 𝒜) (.time b hb) β H F x j l) y
              (t + y/2))) ∂labelLaw (.time b hb)) ^ (2*s) := by
  obtain ⟨C, hC, hpt⟩ := letter_point hs0 hs
  refine ⟨C * 2 ^ (1 - 2*s), by positivity, fun S _ _ d 𝒜 _ _ _ b hb β H F x j σ hk hσ => ?_⟩
  have := config_ne d
  set J := withSystem 𝒜 (β • H)
  set a := Real.exp (1 / (64 * b)) * ‖letter F x j‖
  set I : ℝ × ℝ → ℝ := fun p => ∫ y, Real.exp (-(3 * Real.pi) * |y|) *
    errSq J σ (jointLetter (𝒜 := 𝒜) (.time b hb) β H F x j p.1) y (p.2 + y/2) with hIdef
  have hJ : J.IsHermitian := herm_system 𝒜 hk
  have hIc : Continuous I := time_line_cont hb hk σ F x j
  have hI0 : ∀ p, 0 ≤ I p := fun p => integral_nonneg fun y =>
    mul_nonneg (Real.exp_pos _).le (errSq_nonneg _ _ _ _ _)
  have ha : 0 ≤ C * a ^ (2 - 4*s) := by positivity
  set K := ENNReal.ofReal (C * a ^ (2 - 4*s))
  have hp : ∀ l t, ENNReal.ofReal (Schatten.sn (1/s) (errW J σ (s : ℂ) (rotation J t
      (jointLetter (𝒜 := 𝒜) (.time b hb) β H F x j l))) ^ 2) ≤
        K * ENNReal.ofReal (I (l, t)) ^ (2*s) := by
    intro l t
    have h := hpt S d 𝒜 (.time b hb) β H F x j l t σ hk hσ
    rw [ENNReal.ofReal_rpow_of_nonneg (hI0 _) (by linarith), ← ENNReal.ofReal_mul ha]
    exact ENNReal.ofReal_le_ofReal h
  have hin : ∀ l, ∫⁻ t in Icc (-1:ℝ) 1, ENNReal.ofReal (I (l, t)) ^ (2*s) ≤
      2 ^ (1 - 2*s) * (∫⁻ t in Icc (-1:ℝ) 1, ENNReal.ofReal (I (l, t))) ^ (2*s) := by
    intro l
    have hm : AEMeasurable (fun t => ENNReal.ofReal (I (l, t))) (volume.restrict (Icc (-1:ℝ) 1)) :=
      (ENNReal.measurable_ofReal.comp
        (hIc.comp (Continuous.prodMk_right l)).measurable).aemeasurable
    have h := lintegral_rpow_jensen (volume.restrict (Icc (-1:ℝ) 1)) hm (q := 2*s)
      (by linarith) (by linarith)
    rwa [Icc_univ] at h
  have hmeas : Measurable (fun l => ∫⁻ t in Icc (-1:ℝ) 1, ENNReal.ofReal (I (l, t))) :=
    (ENNReal.measurable_ofReal.comp hIc.measurable).lintegral_prod_right'
  have hout := lintegral_rpow_jensen (labelLaw (.time b hb)) hmeas.aemeasurable (q := 2*s)
    (by linarith) (by linarith)
  rw [time_law_univ hb, ENNReal.one_rpow, one_mul] at hout
  have hline : ∀ l t, ∫⁻ y, ENNReal.ofReal (Real.exp (-(3 * Real.pi) * |y|) *
      errSq J σ (jointLetter (𝒜 := 𝒜) (.time b hb) β H F x j l) y (t + y/2)) =
        ENNReal.ofReal (I (l, t)) := fun l t => line_lintegral hJ σ _ t
  simp_rw [hline]
  have h2 : (2 : ℝ≥0∞) ^ (1 - 2*s) = ENNReal.ofReal (2 ^ (1 - 2*s)) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by linarith), ENNReal.ofReal_ofNat]
  have hK2 : ENNReal.ofReal (C * 2 ^ (1 - 2*s) * a ^ (2 - 4*s)) = K * 2 ^ (1 - 2*s) := by
    rw [h2, ← ENNReal.ofReal_mul ha]
    congr 1
    ring
  rw [hK2]
  calc ∫⁻ l, (∫⁻ t in Icc (-1:ℝ) 1, ENNReal.ofReal (Schatten.sn (1/s) (errW J σ (s : ℂ)
          (rotation J t (jointLetter (𝒜 := 𝒜) (.time b hb) β H F x j l))) ^ 2))
          ∂labelLaw (.time b hb)
      ≤ ∫⁻ l, (∫⁻ t in Icc (-1:ℝ) 1, K * ENNReal.ofReal (I (l, t)) ^ (2*s))
          ∂labelLaw (.time b hb) :=
        lintegral_mono fun l => lintegral_mono fun t => hp l t
    _ = K * ∫⁻ l, (∫⁻ t in Icc (-1:ℝ) 1, ENNReal.ofReal (I (l, t)) ^ (2*s))
          ∂labelLaw (.time b hb) := by
        simp_rw [lintegral_const_mul' K _ ENNReal.ofReal_ne_top]
    _ ≤ K * ∫⁻ l, 2 ^ (1 - 2*s) * (∫⁻ t in Icc (-1:ℝ) 1, ENNReal.ofReal (I (l, t))) ^ (2*s)
          ∂labelLaw (.time b hb) := by gcongr with l; exact hin l
    _ = K * 2 ^ (1 - 2*s) * ∫⁻ l, (∫⁻ t in Icc (-1:ℝ) 1, ENNReal.ofReal (I (l, t))) ^ (2*s)
          ∂labelLaw (.time b hb) := by
        rw [lintegral_const_mul' _ _ (by rw [h2]; exact ENNReal.ofReal_ne_top), mul_assoc]
    _ ≤ K * 2 ^ (1 - 2*s) * (∫⁻ l, (∫⁻ t in Icc (-1:ℝ) 1, ENNReal.ofReal (I (l, t)))
          ∂labelLaw (.time b hb)) ^ (2*s) := by gcongr

end Barrier.Production
