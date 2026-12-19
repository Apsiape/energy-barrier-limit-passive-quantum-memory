import Barrier.RemoveFinal

/-! Lemma 4.6 of the cited production estimate (removing the Gaussian filters), for both
filter rows, with one constant for all systems with the given local bounds and all
0 < s ≤ s₀ (no dependence on s). -/

noncomputable section
open Matrix MeasureTheory Filter Topology Set Complex
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder ENNReal
open TwoD TwoD.B
namespace Barrier.Production
set_option linter.unusedSectionVars false

open Schatten LightCone

/-- The sum of the unfiltered errors is the square of the vector norm at time zero. -/
theorem letterVec_zero {S : Type} [Fintype S] [DecidableEq S] {d : Sites S} (𝒜 : Type)
    [Fintype 𝒜] [DecidableEq 𝒜] (h : Interaction d) (β : ℝ) (F : Tests d)
    (σ : Op (𝒜 × Config d)) (s p : ℝ) :
    ∑ x, ∑ k, sn p (errW (withSystem 𝒜 (β • energy h)) σ (s : ℂ)
      (withSystem 𝒜 (letter F x k))) ^ 2 = vnorm p (letterVec 𝒜 h β F σ s 0) ^ 2 := by
  rw [vnorm_sq, Fintype.sum_sigma]
  simp only [letterVec, rot_zero]

/-- A scalar signal of the compact family is continuous. -/
theorem family_cont {C : ℝ} {g : ℝ → ℂ} (hg : g ∈ Scan.family C) : Continuous g :=
  (Scan.family_equicont (g := fun _ : Unit => g) (fun _ => hg)).continuous ()

/-- The window bound for one label: the Gaussian observations of the signal. -/
theorem window_bound {C a w ε N k : ℝ} (ha : 0 < a) {G : ℝ → ℂ} (hG : G ∈ Scan.family C)
    (hobs : ε ≤ ∫ t in Icc (-(1/2):ℝ) (1/2), ‖Scan.scan a G t w‖ ^ (2:ℝ)) (hk : 0 ≤ k)
    {c : ℝ} (hc : |c| ≤ 1/2) :
    ENNReal.ofReal (N ^ 2 * k * ε) ≤ ∫⁻ t in Icc (-1:ℝ) 1,
      ENNReal.ofReal (N ^ 2 * (Real.sqrt k * ‖Scan.scan a G (t + c) w‖) ^ 2) := by
  have hcont := Scan.scan_cont ha (family_cont hG) hG.1 w
  have hf : Continuous (fun t => N ^ 2 * (Real.sqrt k * ‖Scan.scan a G t w‖) ^ 2) := by
    fun_prop
  refine le_trans ?_ (shift_window hf (fun t => by positivity) hc)
  apply ENNReal.ofReal_le_ofReal
  have e : ∀ t, N ^ 2 * (Real.sqrt k * ‖Scan.scan a G t w‖) ^ 2 =
      N ^ 2 * k * ‖Scan.scan a G t w‖ ^ (2:ℝ) := fun t => by
    rw [mul_pow, Real.sq_sqrt hk, Real.rpow_two]
    ring
  simp_rw [e]
  rw [integral_const_mul, show (-1/2 : ℝ) = -(1/2) by norm_num]
  exact mul_le_mul_of_nonneg_left hobs (by positivity)

/-- Lemma 4.6 for the time row. -/
theorem remove_time (bd : Bounds) {β : ℝ} (hβ : 0 < β) {b : ℝ} (hb : 0 < b) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : Type) [Fintype S] [DecidableEq S] (d : Sites S) (h : Interaction d)
      (𝒜 : Type) [Fintype 𝒜] [DecidableEq 𝒜] (F : Tests d) (σ : Op (𝒜 × Config d)) (s : ℝ),
      Bounded bd β h → 0 < s → s ≤ s₀ bd →
      ENNReal.ofReal (∑ x, ∑ k, sn (1/s) (errW (withSystem 𝒜 (β • energy h)) σ (s : ℂ)
          (withSystem 𝒜 (letter F x k))) ^ 2) ≤
        ENNReal.ofReal C * ∑ x, ∑ j, ∫⁻ l, (∫⁻ t in Icc (-1:ℝ) 1, ENNReal.ofReal (sn (1/s)
          (errW (withSystem 𝒜 (β • energy h)) σ (s : ℂ) (rotation (withSystem 𝒜 (β • energy h)) t
            (jointLetter (𝒜 := 𝒜) (.time b hb) β (energy h) F x j l))) ^ 2))
              ∂labelLaw (.time b hb) := by
  obtain ⟨ε, hε, hobs⟩ := Scan.observe_uniform (r := 2) (ρ := 1/2) two_pos (by norm_num)
    (1 / (4 * b)) (1 + derivConst bd) (1 / (8 * b)) (by positivity)
    (by linarith [derivConst_nonneg bd])
  set δ := min 1 (β / 2) with hδdef
  have hδ : 0 < δ := lt_min one_pos (by linarith)
  have hδβ : δ ≤ β / 2 := min_le_right _ _
  set k := ‖gaussP b‖⁻¹ ^ 2 with hkdef
  have hg := gaussP_norm_pos hb
  have hk : 0 < k := by positivity
  refine ⟨(δ * k * ε)⁻¹, by positivity, ?_⟩
  intro S _ _ d h 𝒜 _ _ F σ s hh hs0 hs
  have hp := one_lt_inv_s hs0 hs
  have hsa : |s| ≤ s₀ bd := by rw [abs_of_pos hs0]; exact hs
  rw [letterVec_zero]
  set N := vnorm (1/s) (letterVec 𝒜 h β F σ s 0) with hNdef
  rcases (vnorm_nonneg (1/s) (letterVec 𝒜 h β F σ s 0)).eq_or_lt with hN0 | hNpos
  · rw [show N = 0 from hNdef.trans hN0.symm]
    simp
  rw [← hNdef] at hNpos
  obtain ⟨Y, hY, hGf⟩ := signal_family hp (derivConst_nonneg bd)
    (letterVec_deriv (𝒜 := 𝒜) (h := h) (β := β) (F := F) (σ := σ) s) (vec_deriv hh hsa hp) hNpos
  set G : ℝ → ℂ := fun t => (∑ j, trace (letterVec 𝒜 h β F σ s t j * Y j)) / (N : ℂ) with hGdef
  have hN : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hNpos.ne'
  have hGN : ∀ u, ∑ j, trace (letterVec 𝒜 h β F σ s u j * Y j) = N * G u := fun u => by
    simp only [G]
    field_simp
  have hGfam : G ∈ Scan.family (1 + derivConst bd) := hGf
  set J := withSystem 𝒜 (β • energy h)
  set f : (Σ x : S, Labels d x) → ℝ × ℝ → ℝ≥0∞ := fun j q => ENNReal.ofReal (sn (1/s)
    (errW J σ (s : ℂ) (rotation J q.2 (jointLetter (𝒜 := 𝒜) (.time b hb) β (energy h) F j.1 j.2
      q.1))) ^ 2) with hfdef
  have hf : ∀ j, Measurable (f j) := fun j =>
    err_meas hp (jointLetter_time_cont hb (energy_herm h β) F j.1 j.2) _ _ _
  have hR : ∫⁻ l, (∫⁻ t in Icc (-1:ℝ) 1, ENNReal.ofReal (∑ j : (Σ x : S, Labels d x),
      sn (1/s) (errW J σ (s : ℂ) (rotation J t
        (jointLetter (𝒜 := 𝒜) (.time b hb) β (energy h) F j.1 j.2 l))) ^ 2)) ∂labelLaw (.time b hb) =
      ∑ x, ∑ j, ∫⁻ l, (∫⁻ t in Icc (-1:ℝ) 1, ENNReal.ofReal (sn (1/s)
        (errW J σ (s : ℂ) (rotation J t
          (jointLetter (𝒜 := 𝒜) (.time b hb) β (energy h) F x j l))) ^ 2)) ∂labelLaw (.time b hb) := by
    calc _ = ∫⁻ l, (∫⁻ t in Icc (-1:ℝ) 1, ∑ j, f j (l, t)) ∂labelLaw (.time b hb) := by
          congr 1
          funext l
          congr 1
          funext t
          exact ENNReal.ofReal_sum_of_nonneg (fun j _ => sq_nonneg _)
      _ = ∑ j, ∫⁻ l, (∫⁻ t in Icc (-1:ℝ) 1, f j (l, t)) ∂labelLaw (.time b hb) :=
          (sum_lint_exchange _ f hf).symm
      _ = _ := Fintype.sum_sigma _
  rw [← hR]
  have hw : ((-1/4 : ℝ) / (2 * b)) ∈ Icc (-(1 / (8 * b))) (1 / (8 * b)) := by
    have e : (-1/4 : ℝ) / (2 * b) = -(1 / (8 * b)) := by field_simp; ring
    rw [e]
    exact ⟨le_rfl, by have : 0 < 1 / (8 * b) := by positivity
                      linarith⟩
  have hobs' := hobs G hGfam _ hw
  have hl : ∀ l ∈ Icc (-δ) δ, ENNReal.ofReal (N ^ 2 * k * ε) ≤
      ∫⁻ t in Icc (-1:ℝ) 1, ENNReal.ofReal (∑ j : (Σ x : S, Labels d x),
        sn (1/s) (errW J σ (s : ℂ) (rotation J t
          (jointLetter (𝒜 := 𝒜) (.time b hb) β (energy h) F j.1 j.2 l))) ^ 2) := by
    intro l hl
    have hc : |l / β| ≤ 1/2 := by
      rw [abs_div, abs_of_pos hβ, div_le_iff₀ hβ]
      have := abs_le.mpr ⟨hl.1, hl.2⟩
      linarith
    refine (window_bound (by positivity) hGfam hobs' hk.le hc).trans (lintegral_mono fun t => ?_)
    apply ENNReal.ofReal_le_ofReal
    rw [hkdef, Real.sqrt_sq (by positivity)]
    exact obs_time hb hNpos Y hY G hGN t l
  have hlab : labelLaw (.time b hb) = (2 : ℝ≥0∞)⁻¹ • volume.restrict (Icc (-1 : ℝ) 1) := rfl
  have key : ENNReal.ofReal (δ * k * ε * N ^ 2) ≤ ∫⁻ l, (∫⁻ t in Icc (-1:ℝ) 1,
      ENNReal.ofReal (∑ j : (Σ x : S, Labels d x), sn (1/s) (errW J σ (s : ℂ) (rotation J t
        (jointLetter (𝒜 := 𝒜) (.time b hb) β (energy h) F j.1 j.2 l))) ^ 2)) ∂labelLaw (.time b hb) := by
    rw [hlab, lintegral_smul_measure]
    have hsub : Icc (-δ) δ ⊆ Icc (-1 : ℝ) 1 :=
      Icc_subset_Icc (by linarith [min_le_left 1 (β / 2)]) (min_le_left _ _)
    calc ENNReal.ofReal (δ * k * ε * N ^ 2) =
          (2 : ℝ≥0∞)⁻¹ * (ENNReal.ofReal (N ^ 2 * k * ε) * volume (Icc (-δ) δ)) := by
          rw [Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity),
            show (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1/2) by
              rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat],
            ← ENNReal.ofReal_mul (by norm_num)]
          congr 1
          ring
      _ = (2 : ℝ≥0∞)⁻¹ * ∫⁻ l in Icc (-δ) δ, ENNReal.ofReal (N ^ 2 * k * ε) := by
          rw [setLIntegral_const]
      _ ≤ (2 : ℝ≥0∞)⁻¹ * ∫⁻ l in Icc (-δ) δ, (∫⁻ t in Icc (-1:ℝ) 1, ENNReal.ofReal
            (∑ j : (Σ x : S, Labels d x), sn (1/s) (errW J σ (s : ℂ) (rotation J t
              (jointLetter (𝒜 := 𝒜) (.time b hb) β (energy h) F j.1 j.2 l))) ^ 2)) := by
          refine mul_le_mul_of_nonneg_left ?_ zero_le
          exact lintegral_mono_ae ((ae_restrict_iff' measurableSet_Icc).mpr
            (Eventually.of_forall hl))
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ zero_le
          exact lintegral_mono_set hsub
  have hfin : ENNReal.ofReal (N ^ 2) =
      ENNReal.ofReal (δ * k * ε)⁻¹ * ENNReal.ofReal (δ * k * ε * N ^ 2) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  rw [hfin]
  exact mul_le_mul_of_nonneg_left key zero_le

/-- Lemma 4.6 for the frequency row, with the bare Gaussian letters on labels in [-1, 1]. -/
theorem remove_freq (bd : Bounds) (β : ℝ) {b : ℝ} (hb : 0 < b) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : Type) [Fintype S] [DecidableEq S] (d : Sites S) (h : Interaction d)
      (𝒜 : Type) [Fintype 𝒜] [DecidableEq 𝒜] (F : Tests d) (σ : Op (𝒜 × Config d)) (s : ℝ),
      Bounded bd β h → 0 < s → s ≤ s₀ bd →
      ENNReal.ofReal (∑ x, ∑ k, sn (1/s) (errW (withSystem 𝒜 (β • energy h)) σ (s : ℂ)
          (withSystem 𝒜 (letter F x k))) ^ 2) ≤
        ENNReal.ofReal C * ∑ x, ∑ j, ∫⁻ l in Icc (-1:ℝ) 1, (∫⁻ t in Icc (-1:ℝ) 1,
          ENNReal.ofReal (sn (1/s) (errW (withSystem 𝒜 (β • energy h)) σ (s : ℂ)
            (rotation (withSystem 𝒜 (β • energy h)) t
              (freqLetter (𝒜 := 𝒜) b β l (energy h) F x j))) ^ 2)) := by
  obtain ⟨ε, hε, hobs⟩ := Scan.observe_uniform (r := 2) (ρ := 1/2) two_pos (by norm_num)
    (1 / (4 * b)) (1 + derivConst bd) |β| (by positivity) (by linarith [derivConst_nonneg bd])
  set k := ‖gaussP b‖⁻¹ ^ 2 with hkdef
  have hg := gaussP_norm_pos hb
  have hk : 0 < k := by positivity
  refine ⟨(2 * k * ε)⁻¹, by positivity, ?_⟩
  intro S _ _ d h 𝒜 _ _ F σ s hh hs0 hs
  have hp := one_lt_inv_s hs0 hs
  have hsa : |s| ≤ s₀ bd := by rw [abs_of_pos hs0]; exact hs
  rw [letterVec_zero]
  set N := vnorm (1/s) (letterVec 𝒜 h β F σ s 0) with hNdef
  rcases (vnorm_nonneg (1/s) (letterVec 𝒜 h β F σ s 0)).eq_or_lt with hN0 | hNpos
  · rw [show N = 0 from hNdef.trans hN0.symm]
    simp
  rw [← hNdef] at hNpos
  obtain ⟨Y, hY, hGf⟩ := signal_family hp (derivConst_nonneg bd)
    (letterVec_deriv (𝒜 := 𝒜) (h := h) (β := β) (F := F) (σ := σ) s) (vec_deriv hh hsa hp) hNpos
  set G : ℝ → ℂ := fun t => (∑ j, trace (letterVec 𝒜 h β F σ s t j * Y j)) / (N : ℂ) with hGdef
  have hN : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hNpos.ne'
  have hGN : ∀ u, ∑ j, trace (letterVec 𝒜 h β F σ s u j * Y j) = N * G u := fun u => by
    simp only [G]
    field_simp
  have hGfam : G ∈ Scan.family (1 + derivConst bd) := hGf
  set J := withSystem 𝒜 (β • energy h)
  set f : (Σ x : S, Labels d x) → ℝ × ℝ → ℝ≥0∞ := fun j q => ENNReal.ofReal (sn (1/s)
    (errW J σ (s : ℂ) (rotation J q.2 (freqLetter (𝒜 := 𝒜) b β q.1 (energy h) F j.1 j.2))) ^ 2)
    with hfdef
  have hf : ∀ j, Measurable (f j) := fun j =>
    err_meas hp (freqLetter_cont b (energy_herm h β) F j.1 j.2) _ _ _
  have hR : ∫⁻ l in Icc (-1:ℝ) 1, (∫⁻ t in Icc (-1:ℝ) 1, ENNReal.ofReal
      (∑ j : (Σ x : S, Labels d x), sn (1/s) (errW J σ (s : ℂ) (rotation J t
        (freqLetter (𝒜 := 𝒜) b β l (energy h) F j.1 j.2))) ^ 2)) =
      ∑ x, ∑ j, ∫⁻ l in Icc (-1:ℝ) 1, (∫⁻ t in Icc (-1:ℝ) 1, ENNReal.ofReal (sn (1/s)
        (errW J σ (s : ℂ) (rotation J t (freqLetter (𝒜 := 𝒜) b β l (energy h) F x j))) ^ 2)) := by
    calc _ = ∫⁻ l in Icc (-1:ℝ) 1, (∫⁻ t in Icc (-1:ℝ) 1, ∑ j, f j (l, t)) := by
          congr 1
          funext l
          congr 1
          funext t
          exact ENNReal.ofReal_sum_of_nonneg (fun j _ => sq_nonneg _)
      _ = ∑ j, ∫⁻ l in Icc (-1:ℝ) 1, (∫⁻ t in Icc (-1:ℝ) 1, f j (l, t)) :=
          (sum_lint_exchange _ f hf).symm
      _ = _ := Fintype.sum_sigma _
  rw [← hR]
  have hl : ∀ l ∈ Icc (-1:ℝ) 1, ENNReal.ofReal (N ^ 2 * k * ε) ≤
      ∫⁻ t in Icc (-1:ℝ) 1, ENNReal.ofReal (∑ j : (Σ x : S, Labels d x),
        sn (1/s) (errW J σ (s : ℂ) (rotation J t
          (freqLetter (𝒜 := 𝒜) b β l (energy h) F j.1 j.2))) ^ 2) := by
    intro l hl
    have hw : ((2 * b * β * l : ℝ) / (2 * b)) ∈ Icc (-|β|) |β| := by
      have e : (2 * b * β * l : ℝ) / (2 * b) = β * l := by field_simp
      rw [e]
      have hl' : |l| ≤ 1 := abs_le.mpr ⟨hl.1, hl.2⟩
      have : |β * l| ≤ |β| := by
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) hl'
      exact abs_le.mp this
    have hobs' := hobs G hGfam _ hw
    refine (window_bound (by positivity) hGfam hobs' hk.le (c := 0) (by norm_num)).trans
      (lintegral_mono fun t => ?_)
    apply ENNReal.ofReal_le_ofReal
    rw [hkdef, Real.sqrt_sq (by positivity)]
    exact obs_freq hb hNpos Y hY G hGN t l
  have key : ENNReal.ofReal (2 * k * ε * N ^ 2) ≤ ∫⁻ l in Icc (-1:ℝ) 1, (∫⁻ t in Icc (-1:ℝ) 1,
      ENNReal.ofReal (∑ j : (Σ x : S, Labels d x), sn (1/s) (errW J σ (s : ℂ) (rotation J t
        (freqLetter (𝒜 := 𝒜) b β l (energy h) F j.1 j.2))) ^ 2)) := by
    calc ENNReal.ofReal (2 * k * ε * N ^ 2) =
          ENNReal.ofReal (N ^ 2 * k * ε) * volume (Icc (-1:ℝ) 1) := by
          rw [Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          ring
      _ = ∫⁻ l in Icc (-1:ℝ) 1, ENNReal.ofReal (N ^ 2 * k * ε) := by
          rw [setLIntegral_const]
      _ ≤ _ := lintegral_mono_ae ((ae_restrict_iff' measurableSet_Icc).mpr
            (Eventually.of_forall hl))
  have hfin : ENNReal.ofReal (N ^ 2) =
      ENNReal.ofReal (2 * k * ε)⁻¹ * ENNReal.ofReal (2 * k * ε * N ^ 2) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  rw [hfin]
  exact mul_le_mul_of_nonneg_left key zero_le

end Barrier.Production
