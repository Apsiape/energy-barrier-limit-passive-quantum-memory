import Barrier.ExplicitStrip

/-! Lemma 4.4 (summed over letters, labels and times) with the constant written out: the
chain `letter_point`, `time_letter_jensen`, `time_tests` and its frequency-row counterpart,
for any constant C of the single-operator strip interpolation at s (`StripAt s C`), in
particular C = `stripC s`. The proofs are those of LinePoint, LineJensen, LineTime and
FreqTests with the constant passed through. -/

noncomputable section
open Matrix MeasureTheory Filter Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder ENNReal
open TwoD TwoD.B
namespace Barrier.Production
set_option linter.unusedSectionVars false
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `letter_point` with the strip constant passed through. -/
theorem letter_point_at {s C : ℝ} (hs0 : 0 < s) (hs : s < 1/2) (hC : 0 < C)
    (hC' : StripAt s C) :
    ∀ (S : Type) [Fintype S] [DecidableEq S] (d : Sites S) (𝒜 : Type) [Fintype 𝒜]
      [DecidableEq 𝒜] (f : FilterData) (β : ℝ) (H : Alg d) (F : Tests d) (x : S)
      (j : Labels d x) (l t : ℝ) (σ : Op (𝒜 × Config d)), (β • H).IsHermitian → σ.PosDef →
      Schatten.sn (1/s) (errW (withSystem 𝒜 (β • H)) σ (s : ℂ)
          (rotation (withSystem 𝒜 (β • H)) t (jointLetter f β H F x j l))) ^ 2 ≤
        C * (filterSize f l * ‖letter F x j‖) ^ (2 - 4*s) *
          (∫ y, Real.exp (-(3 * Real.pi) * |y|) *
            errSq (withSystem 𝒜 (β • H)) σ (jointLetter f β H F x j l) y (t + y/2)) ^ (2*s) := by
  intro S _ _ d 𝒜 _ _ f β H F x j l t σ hk hσ
  set J := withSystem 𝒜 (β • H)
  set Q := jointLetter (𝒜 := 𝒜) f β H F x j l
  have hJ : J.IsHermitian := herm_system 𝒜 hk
  have h := hC' (𝒜 × Config d) J σ (rotation J t Q) hJ hσ
  have hI : 0 ≤ (∫ y, Real.exp (-(3 * Real.pi) * |y|) * errSq J σ Q y (t + y/2)) ^ (2*s) :=
    Real.rpow_nonneg (integral_nonneg fun y =>
      mul_nonneg (Real.exp_pos _).le (errSq_nonneg _ _ _ _ _)) _
  have he : ∀ y, errSq J σ Q y (t + y/2) =
      (trace ((errW J σ (edgePoint y) (rotation J t Q))ᴴ *
        errW J σ (edgePoint y) (rotation J t Q))).re := fun y => errSq_shift J σ Q t y
  simp_rw [he] at hI ⊢
  have hn : ‖rotation J t Q‖ ≤ filterSize f l * ‖letter F x j‖ :=
    (rotation_norm hJ t Q).le.trans (jointLetter_norm f β hk F x j l)
  have hp := Real.rpow_le_rpow (norm_nonneg _) hn (by linarith : (0:ℝ) ≤ 2 - 4*s)
  exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hC.le) hI)

/-- `time_letter_jensen` with the strip constant passed through. -/
theorem time_letter_jensen_at {s C : ℝ} (hs0 : 0 < s) (hs : s < 1/2) (hC : 0 < C)
    (hC' : StripAt s C) :
    ∀ (S : Type) [Fintype S] [DecidableEq S] (d : Sites S) (𝒜 : Type) [Fintype 𝒜]
      [DecidableEq 𝒜] [Nonempty 𝒜] (b : ℝ) (hb : 0 < b) (β : ℝ) (H : Alg d) (F : Tests d)
      (x : S) (j : Labels d x) (σ : Op (𝒜 × Config d)), (β • H).IsHermitian → σ.PosDef →
      ∫⁻ l, (∫⁻ t in Icc (-1:ℝ) 1, ENNReal.ofReal (Schatten.sn (1/s)
          (errW (withSystem 𝒜 (β • H)) σ (s : ℂ) (rotation (withSystem 𝒜 (β • H)) t
            (jointLetter (𝒜 := 𝒜) (.time b hb) β H F x j l))) ^ 2)) ∂labelLaw (.time b hb) ≤
        ENNReal.ofReal (C * 2 ^ (1 - 2*s) * (Real.exp (1 / (64 * b)) * ‖letter F x j‖) ^ (2 - 4*s)) *
          (∫⁻ l, (∫⁻ t in Icc (-1:ℝ) 1, ∫⁻ y, ENNReal.ofReal (Real.exp (-(3 * Real.pi) * |y|) *
            errSq (withSystem 𝒜 (β • H)) σ (jointLetter (𝒜 := 𝒜) (.time b hb) β H F x j l) y
              (t + y/2))) ∂labelLaw (.time b hb)) ^ (2*s) := by
  have hpt := letter_point_at hs0 hs hC hC'
  intro S _ _ d 𝒜 _ _ _ b hb β H F x j σ hk hσ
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

/-- `time_tests` with the strip constant passed through. -/
theorem time_tests_at {s C : ℝ} (hs0 : 0 < s) (hs : s < 1/2) (hC : 0 < C)
    (hC' : StripAt s C) :
    ∀ (S : Type) [Fintype S] [DecidableEq S] (d : Sites S) (𝒜 : Type) [Fintype 𝒜]
      [DecidableEq 𝒜] [Nonempty 𝒜] (bath : Bath) (b : ℝ) (hb : 0 < b),
      bath.filter = .time b hb →
      ∀ (β : ℝ) (H₀ : Alg d) (F : Tests d) (M : SuperC (Config d)) (ρ : Op (𝒜 × Config d)),
      (β • H₀).IsHermitian → regular bath β H₀ F M → FormFinite bath.filter β H₀ F →
      State ρ → ρ.PosDef →
      ∃ V : Rotations (β • H₀),
        ∑ x, ∑ j, ∫⁻ l, (∫⁻ t in Icc (-1:ℝ) 1, ENNReal.ofReal (Schatten.sn (1/s)
          (errW (withSystem 𝒜 (β • H₀)) (extend (rotMap V) ρ) (s : ℂ)
            (rotation (withSystem 𝒜 (β • H₀)) t
              (jointLetter (𝒜 := 𝒜) (.time b hb) β H₀ F x j l))) ^ 2))
              ∂labelLaw (.time b hb) ≤
        (∑ x, ∑ j, ENNReal.ofReal (C * 2 ^ (1 - 2*s) * (Real.exp (1 / (64 * b)) * ‖letter F x j‖) ^ (2 - 4*s)) ^
            (1 / (1 - 2*s))) ^ (1 - 2*s) *
          (ENNReal.ofReal (production (β • H₀) M ρ) /
            ENNReal.ofReal (bath.cd * Real.exp (-(2 * Real.pi)))) ^ (2*s) := by
  have hJ := time_letter_jensen_at hs0 hs hC hC'
  intro S _ _ d 𝒜 _ _ _ bath b hb hfilt β H₀ F M ρ hk hreg hff hρ hp
  rcases bath with ⟨filt, cd, hcd⟩
  simp only at hfilt
  subst hfilt
  obtain ⟨V, hV⟩ := line_tests (𝒜 := 𝒜) (b := ⟨.time b hb, cd, hcd⟩) hk hreg hff hρ hp
  refine ⟨V, ?_⟩
  obtain ⟨W, hw, _, he⟩ := extend_rot (A := 𝒜) hk V
  have hσ : (extend (rotMap V) ρ).PosDef := by
    rw [he]
    exact QIT.posDef_unitary_conj ⟨W, hw⟩ hp
  set Y : (x : S) → Labels d x → ℝ≥0∞ := fun x j =>
    ∫⁻ l, (∫⁻ t in Icc (-1:ℝ) 1, ∫⁻ y, ENNReal.ofReal (Real.exp (-(3 * Real.pi) * |y|) *
      errSq (withSystem 𝒜 (β • H₀)) (extend (rotMap V) ρ)
        (jointLetter (𝒜 := 𝒜) (.time b hb) β H₀ F x j l) y (t + y/2)))
        ∂labelLaw (.time b hb) with hY
  set f : (x : S) → Labels d x → ℝ≥0∞ := fun x j =>
    ENNReal.ofReal (C * 2 ^ (1 - 2*s) * (Real.exp (1 / (64 * b)) * ‖letter F x j‖) ^ (2 - 4*s)) with hf
  have hq0 : 0 < 2*s := by linarith
  have hq1 : 2*s < 1 := by linarith
  -- each letter
  have h1 : ∀ x j, ∫⁻ l, (∫⁻ t in Icc (-1:ℝ) 1, ENNReal.ofReal (Schatten.sn (1/s)
      (errW (withSystem 𝒜 (β • H₀)) (extend (rotMap V) ρ) (s : ℂ)
        (rotation (withSystem 𝒜 (β • H₀)) t
          (jointLetter (𝒜 := 𝒜) (.time b hb) β H₀ F x j l))) ^ 2)) ∂labelLaw (.time b hb) ≤
        f x j * Y x j ^ (2*s) := fun x j =>
    hJ S d 𝒜 b hb β H₀ F x j (extend (rotMap V) ρ) hk hσ
  -- Hölder over letters
  have h2 := sum_holder (Finset.univ : Finset (Σ x, Labels d x)) (fun p => f p.1 p.2)
    (fun p => Y p.1 p.2) hq0 hq1
  simp only [Fintype.sum_sigma] at h2
  -- line_tests
  have hc0 : 0 < cd * Real.exp (-(2 * Real.pi)) := mul_pos hcd (Real.exp_pos _)
  have h3 : ∑ x, ∑ j, Y x j ≤ ENNReal.ofReal (production (β • H₀) M ρ) /
      ENNReal.ofReal (cd * Real.exp (-(2 * Real.pi))) := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hc0).ne')
      (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    exact hV
  calc ∑ x, ∑ j, ∫⁻ l, (∫⁻ t in Icc (-1:ℝ) 1, ENNReal.ofReal (Schatten.sn (1/s)
          (errW (withSystem 𝒜 (β • H₀)) (extend (rotMap V) ρ) (s : ℂ)
            (rotation (withSystem 𝒜 (β • H₀)) t
              (jointLetter (𝒜 := 𝒜) (.time b hb) β H₀ F x j l))) ^ 2))
              ∂labelLaw (.time b hb)
      ≤ ∑ x, ∑ j, f x j * Y x j ^ (2*s) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun j _ => h1 x j
    _ ≤ (∑ x, ∑ j, f x j ^ (1 / (1 - 2*s))) ^ (1 - 2*s) * (∑ x, ∑ j, Y x j) ^ (2*s) := h2
    _ ≤ _ := by
        gcongr

/-- `freq_point` with the strip constant passed through. -/
theorem freq_point_at {s C : ℝ} (hs0 : 0 < s) (hs : s < 1/2) (hC : 0 < C)
    (hC' : StripAt s C) :
    ∀ (S : Type) [Fintype S] [DecidableEq S] (d : Sites S) (𝒜 : Type) [Fintype 𝒜]
      [DecidableEq 𝒜] (b : ℝ) (_ : 0 < b) (β : ℝ) (H : Alg d) (F : Tests d) (x : S)
      (j : Labels d x) (l t : ℝ) (σ : Op (𝒜 × Config d)), (β • H).IsHermitian → σ.PosDef →
      Schatten.sn (1/s) (errW (withSystem 𝒜 (β • H)) σ (s : ℂ)
          (rotation (withSystem 𝒜 (β • H)) t (freqLetter (𝒜 := 𝒜) b β l H F x j))) ^ 2 ≤
        C * ‖letter F x j‖ ^ (2 - 4*s) *
          (∫ y, Real.exp (-(3 * Real.pi) * |y|) *
            errSq (withSystem 𝒜 (β • H)) σ (freqLetter (𝒜 := 𝒜) b β l H F x j) y
              (t + y/2)) ^ (2*s) := by
  intro S _ _ d 𝒜 _ _ b hb β H F x j l t σ hk hσ
  set J := withSystem 𝒜 (β • H)
  set Q := freqLetter (𝒜 := 𝒜) b β l H F x j
  have hJ : J.IsHermitian := herm_system 𝒜 hk
  have h := hC' (𝒜 × Config d) J σ (rotation J t Q) hJ hσ
  have hI : 0 ≤ (∫ y, Real.exp (-(3 * Real.pi) * |y|) * errSq J σ Q y (t + y/2)) ^ (2*s) :=
    Real.rpow_nonneg (integral_nonneg fun y =>
      mul_nonneg (Real.exp_pos _).le (errSq_nonneg _ _ _ _ _)) _
  have he : ∀ y, errSq J σ Q y (t + y/2) =
      (trace ((errW J σ (edgePoint y) (rotation J t Q))ᴴ *
        errW J σ (edgePoint y) (rotation J t Q))).re := fun y => errSq_shift J σ Q t y
  simp_rw [he] at hI ⊢
  have hn : ‖rotation J t Q‖ ≤ ‖letter F x j‖ :=
    (rotation_norm hJ t Q).le.trans (freqLetter_norm b hb β l hk F x j)
  have hp := Real.rpow_le_rpow (norm_nonneg _) hn (by linarith : (0:ℝ) ≤ 2 - 4*s)
  exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hC.le) hI)

/-- `freq_letter_jensen` with the strip constant passed through. -/
theorem freq_letter_jensen_at {s C : ℝ} (hs0 : 0 < s) (hs : s < 1/2) (hC : 0 < C)
    (hC' : StripAt s C) :
    ∀ (S : Type) [Fintype S] [DecidableEq S] (d : Sites S) (𝒜 : Type) [Fintype 𝒜]
      [DecidableEq 𝒜] [Nonempty 𝒜] (b : ℝ) (_ : 0 < b) (β : ℝ) (H : Alg d) (F : Tests d)
      (x : S) (j : Labels d x) (σ : Op (𝒜 × Config d)), (β • H).IsHermitian → σ.PosDef →
      ∫⁻ l in Icc (-1:ℝ) 1, (∫⁻ t in Icc (-1:ℝ) 1, ENNReal.ofReal (Schatten.sn (1/s)
          (errW (withSystem 𝒜 (β • H)) σ (s : ℂ) (rotation (withSystem 𝒜 (β • H)) t
            (freqLetter (𝒜 := 𝒜) b β l H F x j))) ^ 2)) ≤
        ENNReal.ofReal (C * (2 ^ (1 - 2*s) * 2 ^ (1 - 2*s)) * ‖letter F x j‖ ^ (2 - 4*s)) *
          (∫⁻ l in Icc (-1:ℝ) 1, (∫⁻ t in Icc (-1:ℝ) 1, ∫⁻ y,
            ENNReal.ofReal (Real.exp (-(3 * Real.pi) * |y|) *
              errSq (withSystem 𝒜 (β • H)) σ (freqLetter (𝒜 := 𝒜) b β l H F x j) y
                (t + y/2)))) ^ (2*s) := by
  have hpt := freq_point_at hs0 hs hC hC'
  intro S _ _ d 𝒜 _ _ _ b hb β H F x j σ hk hσ
  have := config_ne d
  set J := withSystem 𝒜 (β • H)
  set a := ‖letter F x j‖
  set I : ℝ × ℝ → ℝ := fun p => ∫ y, Real.exp (-(3 * Real.pi) * |y|) *
    errSq J σ (freqLetter (𝒜 := 𝒜) b β p.1 H F x j) y (p.2 + y/2) with hIdef
  have hJ : J.IsHermitian := herm_system 𝒜 hk
  have hIc : Continuous I := freq_line_cont hb hk σ F x j
  have hI0 : ∀ p, 0 ≤ I p := fun p => integral_nonneg fun y =>
    mul_nonneg (Real.exp_pos _).le (errSq_nonneg _ _ _ _ _)
  have ha : 0 ≤ C * a ^ (2 - 4*s) := by positivity
  set K := ENNReal.ofReal (C * a ^ (2 - 4*s))
  have hp : ∀ l t, ENNReal.ofReal (Schatten.sn (1/s) (errW J σ (s : ℂ) (rotation J t
      (freqLetter (𝒜 := 𝒜) b β l H F x j))) ^ 2) ≤ K * ENNReal.ofReal (I (l, t)) ^ (2*s) := by
    intro l t
    have h := hpt S d 𝒜 b hb β H F x j l t σ hk hσ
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
  have hout := lintegral_rpow_jensen (volume.restrict (Icc (-1:ℝ) 1)) hmeas.aemeasurable
    (q := 2*s) (by linarith) (by linarith)
  rw [Icc_univ] at hout
  have hline : ∀ l t, ∫⁻ y, ENNReal.ofReal (Real.exp (-(3 * Real.pi) * |y|) *
      errSq J σ (freqLetter (𝒜 := 𝒜) b β l H F x j) y (t + y/2)) =
        ENNReal.ofReal (I (l, t)) := fun l t => line_lintegral hJ σ _ t
  simp_rw [hline]
  have h2 : (2 : ℝ≥0∞) ^ (1 - 2*s) = ENNReal.ofReal (2 ^ (1 - 2*s)) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by linarith), ENNReal.ofReal_ofNat]
  have h2t : (2 : ℝ≥0∞) ^ (1 - 2*s) ≠ ⊤ := by rw [h2]; exact ENNReal.ofReal_ne_top
  have hK2 : ENNReal.ofReal (C * (2 ^ (1 - 2*s) * 2 ^ (1 - 2*s)) * a ^ (2 - 4*s)) =
      K * 2 ^ (1 - 2*s) * 2 ^ (1 - 2*s) := by
    rw [h2, ← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  rw [hK2]
  calc ∫⁻ l in Icc (-1:ℝ) 1, (∫⁻ t in Icc (-1:ℝ) 1, ENNReal.ofReal (Schatten.sn (1/s)
          (errW J σ (s : ℂ) (rotation J t (freqLetter (𝒜 := 𝒜) b β l H F x j))) ^ 2))
      ≤ ∫⁻ l in Icc (-1:ℝ) 1, (∫⁻ t in Icc (-1:ℝ) 1, K * ENNReal.ofReal (I (l, t)) ^ (2*s)) :=
        lintegral_mono fun l => lintegral_mono fun t => hp l t
    _ = K * ∫⁻ l in Icc (-1:ℝ) 1, (∫⁻ t in Icc (-1:ℝ) 1, ENNReal.ofReal (I (l, t)) ^ (2*s)) := by
        simp_rw [lintegral_const_mul' K _ ENNReal.ofReal_ne_top]
    _ ≤ K * ∫⁻ l in Icc (-1:ℝ) 1,
          2 ^ (1 - 2*s) * (∫⁻ t in Icc (-1:ℝ) 1, ENNReal.ofReal (I (l, t))) ^ (2*s) := by
        gcongr with l
        exact hin l
    _ = K * 2 ^ (1 - 2*s) *
          ∫⁻ l in Icc (-1:ℝ) 1, (∫⁻ t in Icc (-1:ℝ) 1, ENNReal.ofReal (I (l, t))) ^ (2*s) := by
        rw [lintegral_const_mul' _ _ h2t, mul_assoc]
    _ ≤ K * 2 ^ (1 - 2*s) * (2 ^ (1 - 2*s) *
          (∫⁻ l in Icc (-1:ℝ) 1, (∫⁻ t in Icc (-1:ℝ) 1, ENNReal.ofReal (I (l, t)))) ^ (2*s)) := by
        gcongr
    _ = K * 2 ^ (1 - 2*s) * 2 ^ (1 - 2*s) *
          (∫⁻ l in Icc (-1:ℝ) 1, (∫⁻ t in Icc (-1:ℝ) 1, ENNReal.ofReal (I (l, t)))) ^ (2*s) := by
        rw [mul_assoc (K * _)]

/-- `freq_tests` with the strip constant passed through. -/
theorem freq_tests_at {s C : ℝ} (hs0 : 0 < s) (hs : s < 1/2) (hC : 0 < C)
    (hC' : StripAt s C) :
    ∀ (S : Type) [Fintype S] [DecidableEq S] (d : Sites S) (𝒜 : Type) [Fintype 𝒜]
      [DecidableEq 𝒜] [Nonempty 𝒜] (bath : Bath) (b : ℝ) (hb : 0 < b) (c : ℂ) (hc : c ≠ 0)
      (γ : ℝ → ℝ) (hγ : ∀ x, 0 ≤ γ x)
      (hbd : ∃ a C : ℝ, 0 < a ∧ ∀ x ∈ Set.Icc (-1 : ℝ) 1, a ≤ γ x ∧ γ x ≤ C) (a : ℝ),
      0 < a → (∀ x ∈ Icc (-1:ℝ) 1, a ≤ γ x) →
      bath.filter = .frequency b hb c hc γ hγ hbd →
      ∀ (β : ℝ) (H₀ : Alg d) (F : Tests d) (M : SuperC (Config d)) (ρ : Op (𝒜 × Config d)),
      (β • H₀).IsHermitian → regular bath β H₀ F M → FormFinite bath.filter β H₀ F →
      State ρ → ρ.PosDef →
      ∃ V : Rotations (β • H₀),
        ∑ x, ∑ j, ∫⁻ l in Icc (-1:ℝ) 1, (∫⁻ t in Icc (-1:ℝ) 1, ENNReal.ofReal (Schatten.sn (1/s)
          (errW (withSystem 𝒜 (β • H₀)) (extend (rotMap V) ρ) (s : ℂ)
            (rotation (withSystem 𝒜 (β • H₀)) t (freqLetter (𝒜 := 𝒜) b β l H₀ F x j))) ^ 2)) ≤
        (∑ x, ∑ j, ENNReal.ofReal (C * (2 ^ (1 - 2*s) * 2 ^ (1 - 2*s)) * ‖letter F x j‖ ^ (2 - 4*s)) ^ (1 / (1 - 2*s))) ^ (1 - 2*s) *
          (ENNReal.ofReal (production (β • H₀) M ρ) /
            ENNReal.ofReal (bath.cd * Real.exp (-(2 * Real.pi))) /
              ENNReal.ofReal (‖c‖ ^ 2 * a)) ^ (2*s) := by
  have hJ := freq_letter_jensen_at hs0 hs hC hC'
  intro S _ _ d 𝒜 _ _ _ bath b hb c hc γ hγ hbd a ha haγ hfilt β H₀ F M ρ hk hreg hff hρ hp
  rcases bath with ⟨filt, cd, hcd⟩
  simp only at hfilt
  subst hfilt
  obtain ⟨V, hV⟩ := line_tests (𝒜 := 𝒜) (b := ⟨.frequency b hb c hc γ hγ hbd, cd, hcd⟩)
    hk hreg hff hρ hp
  refine ⟨V, ?_⟩
  obtain ⟨W, hw, _, he⟩ := extend_rot (A := 𝒜) hk V
  have hσ : (extend (rotMap V) ρ).PosDef := by
    rw [he]
    exact QIT.posDef_unitary_conj ⟨W, hw⟩ hp
  set σ := extend (rotMap V) ρ
  set J := withSystem 𝒜 (β • H₀)
  set Y0 : (x : S) → Labels d x → ℝ≥0∞ := fun x j =>
    ∫⁻ l in Icc (-1:ℝ) 1, (∫⁻ t in Icc (-1:ℝ) 1, ∫⁻ y,
      ENNReal.ofReal (Real.exp (-(3 * Real.pi) * |y|) *
        errSq J σ (freqLetter (𝒜 := 𝒜) b β l H₀ F x j) y (t + y/2))) with hY0
  set f : (x : S) → Labels d x → ℝ≥0∞ := fun x j =>
    ENNReal.ofReal (C * (2 ^ (1 - 2*s) * 2 ^ (1 - 2*s)) * ‖letter F x j‖ ^ (2 - 4*s)) with hf
  have hq0 : 0 < 2*s := by linarith
  have hq1 : 2*s < 1 := by linarith
  have hk2 : 0 < ‖c‖ ^ 2 * a := mul_pos (pow_pos (norm_pos_iff.mpr hc) 2) ha
  -- the γ-weighted integrals dominate |c|²a times the bare ones
  have key : ∀ x j, ENNReal.ofReal (‖c‖ ^ 2 * a) * Y0 x j ≤
      ∫⁻ l, (∫⁻ t in Icc (-1:ℝ) 1, ∫⁻ y, ENNReal.ofReal (Real.exp (-(3 * Real.pi) * |y|) *
        errSq J σ (jointLetter (𝒜 := 𝒜) (.frequency b hb c hc γ hγ hbd) β H₀ F x j l) y
          (t + y/2))) ∂labelLaw (.frequency b hb c hc γ hγ hbd) := by
    intro x j
    rw [hY0, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (setLIntegral_mono' measurableSet_Icc fun l hl => ?_).trans
      (setLIntegral_le_lintegral (μ := labelLaw (.frequency b hb c hc γ hγ hbd)) _ _)
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun t => ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun y => ?_
    rw [errSq_freq hb c hc γ hγ hbd hk F x j l J σ y (t + y/2),
      ← ENNReal.ofReal_mul hk2.le]
    apply ENNReal.ofReal_le_ofReal
    have hE : 0 ≤ Real.exp (-(3 * Real.pi) * |y|) *
        errSq J σ (freqLetter (𝒜 := 𝒜) b β l H₀ F x j) y (t + y/2) :=
      mul_nonneg (Real.exp_pos _).le (errSq_nonneg _ _ _ _ _)
    have hc2 : 0 ≤ ‖c‖ ^ 2 := by positivity
    calc ‖c‖ ^ 2 * a * (Real.exp (-(3 * Real.pi) * |y|) *
          errSq J σ (freqLetter (𝒜 := 𝒜) b β l H₀ F x j) y (t + y/2))
        = (‖c‖ ^ 2 * (Real.exp (-(3 * Real.pi) * |y|) *
          errSq J σ (freqLetter (𝒜 := 𝒜) b β l H₀ F x j) y (t + y/2))) * a := by ring
      _ ≤ (‖c‖ ^ 2 * (Real.exp (-(3 * Real.pi) * |y|) *
          errSq J σ (freqLetter (𝒜 := 𝒜) b β l H₀ F x j) y (t + y/2))) * γ l :=
          mul_le_mul_of_nonneg_left (haγ l hl) (mul_nonneg hc2 hE)
      _ = Real.exp (-(3 * Real.pi) * |y|) * (‖c‖ ^ 2 * γ l *
          errSq J σ (freqLetter (𝒜 := 𝒜) b β l H₀ F x j) y (t + y/2)) := by ring
  have h1 : ∀ x j, ∫⁻ l in Icc (-1:ℝ) 1, (∫⁻ t in Icc (-1:ℝ) 1, ENNReal.ofReal (Schatten.sn (1/s)
      (errW J σ (s : ℂ) (rotation J t (freqLetter (𝒜 := 𝒜) b β l H₀ F x j))) ^ 2)) ≤
        f x j * Y0 x j ^ (2*s) := fun x j =>
    hJ S d 𝒜 b hb β H₀ F x j σ hk hσ
  have h2 := sum_holder (Finset.univ : Finset (Σ x, Labels d x)) (fun p => f p.1 p.2)
    (fun p => Y0 p.1 p.2) hq0 hq1
  simp only [Fintype.sum_sigma] at h2
  have hc0 : 0 < cd * Real.exp (-(2 * Real.pi)) := mul_pos hcd (Real.exp_pos _)
  have h3 : ∑ x, ∑ j, (∫⁻ l, (∫⁻ t in Icc (-1:ℝ) 1, ∫⁻ y,
      ENNReal.ofReal (Real.exp (-(3 * Real.pi) * |y|) *
        errSq J σ (jointLetter (𝒜 := 𝒜) (.frequency b hb c hc γ hγ hbd) β H₀ F x j l) y
          (t + y/2))) ∂labelLaw (.frequency b hb c hc γ hγ hbd)) ≤
      ENNReal.ofReal (production (β • H₀) M ρ) /
        ENNReal.ofReal (cd * Real.exp (-(2 * Real.pi))) := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hc0).ne')
      (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    exact hV
  have h4 : ∑ x, ∑ j, Y0 x j ≤ ENNReal.ofReal (production (β • H₀) M ρ) /
      ENNReal.ofReal (cd * Real.exp (-(2 * Real.pi))) / ENNReal.ofReal (‖c‖ ^ 2 * a) := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hk2).ne')
      (Or.inl ENNReal.ofReal_ne_top), Finset.sum_mul]
    refine le_trans (Finset.sum_le_sum fun x _ => ?_) h3
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ => (mul_comm _ _).le.trans (key x j)
  calc ∑ x, ∑ j, ∫⁻ l in Icc (-1:ℝ) 1, (∫⁻ t in Icc (-1:ℝ) 1, ENNReal.ofReal (Schatten.sn (1/s)
          (errW J σ (s : ℂ) (rotation J t (freqLetter (𝒜 := 𝒜) b β l H₀ F x j))) ^ 2))
      ≤ ∑ x, ∑ j, f x j * Y0 x j ^ (2*s) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun j _ => h1 x j
    _ ≤ (∑ x, ∑ j, f x j ^ (1 / (1 - 2*s))) ^ (1 - 2*s) * (∑ x, ∑ j, Y0 x j) ^ (2*s) := h2
    _ ≤ _ := by
        gcongr

end Barrier.Production
