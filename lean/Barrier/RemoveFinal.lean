import Barrier.RemoveObserve

/-! Lemma 4.6 of the cited production estimate (removing the Gaussian filters after summing
the sites): for both filter rows, the summed short-power errors of the unfiltered letters are
bounded by a constant times the summed errors of the filtered letters over the square
[-1, 1]² of labels and times, for every 0 < s ≤ s₀, with one constant for all systems with the
given local bounds, all references and all states. The constant does not depend on s.
The time row uses the label law ½·Lebesgue on [-1, 1] of `time_tests`; the frequency row the
bare Gaussian letters of `freq_tests`. -/

noncomputable section
open Matrix MeasureTheory Filter Topology Set Complex
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder ENNReal
open TwoD TwoD.B
namespace Barrier.Production
set_option linter.unusedSectionVars false

open Schatten LightCone

variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
variable {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜]

/-- The pairing of the filtered vector with a dual family is a Gaussian average. -/
theorem pair_sum {I : Type} [Fintype I] {K : Alg d} (hk : K.IsHermitian) {m g : ℝ → ℂ}
    (hg : Integrable g) (hm : ∀ ω : ℝ, m ω = ∫ s : ℝ, g s * Complex.exp (Complex.I * s * ω))
    (σ : Op (𝒜 × Config d)) (Y : I → Op (𝒜 × Config d)) (w : ℂ) (t : ℝ) (X : I → Alg d) :
    ∑ j, trace (errW (withSystem 𝒜 K) σ w (rotation (withSystem 𝒜 K) t
        (withSystem 𝒜 (adCalc K m (X j)))) * Y j) =
      ∫ v, g v * ∑ j, trace (errW (withSystem 𝒜 K) σ w
        (rotation (withSystem 𝒜 K) (t + v) (withSystem 𝒜 (X j))) * Y j) := by
  simp_rw [obs_integral hk hg hm]
  rw [← integral_finset_sum]
  · congr 1
    funext v
    rw [Finset.mul_sum]
  · intro j _
    have hi := (obsCLM 𝒜 (withSystem 𝒜 K) σ w t (Y j)).integrable_comp
      (evolve_integrable hk hg (X j))
    refine hi.congr (Eventually.of_forall fun v => ?_)
    change obsCLM 𝒜 (withSystem 𝒜 K) σ w t (Y j) (g v • evolve K (X j) v) = _
    rw [map_smul, smul_eq_mul, obsCLM_apply, evolve_rot, withSystem_rotation, rot_add]

theorem s0_le (bd : Bounds) : s₀ bd ≤ 1/4 := by
  have h1 : (1 : ℝ) ≤ bd.m₀ := by exact_mod_cast bd.hm
  have h2 : (1 : ℝ) ≤ bd.I₀ := by exact_mod_cast bd.hI
  have h3 := bd.hJ
  have h4 : (4 : ℝ) ≤ 4 * bd.m₀ * bd.I₀ * bd.J₀ := by
    have : (1 : ℝ) ≤ bd.m₀ * bd.I₀ := one_le_mul_of_one_le_of_one_le h1 h2
    nlinarith [one_le_mul_of_one_le_of_one_le this h3]
  unfold s₀
  rw [one_div]
  exact inv_anti₀ (by norm_num) h4

theorem one_lt_inv_s {bd : Bounds} {s : ℝ} (hs0 : 0 < s) (hs : s ≤ s₀ bd) : 1 < 1 / s := by
  rw [lt_div_iff₀ hs0, one_mul]
  linarith [s0_le bd]

/-- The window shift: on |c| ≤ 1/2 the window [-1, 1] after the shift contains [-1/2, 1/2]. -/
theorem shift_window {f : ℝ → ℝ} (hf : Continuous f) (hf0 : ∀ t, 0 ≤ f t) {c : ℝ}
    (hc : |c| ≤ 1/2) :
    ENNReal.ofReal (∫ t in Icc (-1/2:ℝ) (1/2), f t) ≤
      ∫⁻ t in Icc (-1:ℝ) 1, ENNReal.ofReal (f (t + c)) := by
  have hc' := abs_le.mp hc
  have hsub : Icc (-1/2 - c) (1/2 - c) ⊆ Icc (-1:ℝ) 1 :=
    Icc_subset_Icc (by linarith) (by linarith)
  calc ENNReal.ofReal (∫ t in Icc (-1/2:ℝ) (1/2), f t) =
        ENNReal.ofReal (∫ t in Icc (-1/2 - c) (1/2 - c), f (t + c)) := by
        congr 1
        rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le (by norm_num),
          ← intervalIntegral.integral_of_le (by linarith),
          intervalIntegral.integral_comp_add_right, sub_add_cancel, sub_add_cancel]
    _ = ∫⁻ t in Icc (-1/2 - c) (1/2 - c), ENNReal.ofReal (f (t + c)) :=
        ofReal_integral_eq_lintegral_ofReal
          ((hf.comp (continuous_id.add continuous_const)).integrableOn_Icc)
          (Eventually.of_forall fun t => hf0 _)
    _ ≤ _ := lintegral_mono_set hsub

/-- Exchange of the finite sum with the label and time integrals. -/
theorem sum_lint_exchange {J : Type} [Fintype J] (μ : Measure ℝ) (f : J → ℝ × ℝ → ℝ≥0∞)
    (hf : ∀ j, Measurable (f j)) :
    ∑ j, ∫⁻ l, (∫⁻ t in Icc (-1:ℝ) 1, f j (l, t)) ∂μ =
      ∫⁻ l, (∫⁻ t in Icc (-1:ℝ) 1, ∑ j, f j (l, t)) ∂μ := by
  rw [← lintegral_finset_sum _ (fun j _ => (hf j).lintegral_prod_right')]
  congr 1
  funext l
  exact (lintegral_finset_sum (μ := volume.restrict (Icc (-1:ℝ) 1)) Finset.univ (f := fun j t => f j (l, t)) (fun j _ => (hf j).comp measurable_prodMk_left)).symm

/-- Joint continuity of a rotated error in label and time. -/
theorem err_cont {ι : Type} [Fintype ι] [DecidableEq ι] {Q : ℝ → Op ι} (hQ : Continuous Q)
    (J σ : Op ι) (w : ℂ) :
    Continuous (fun q : ℝ × ℝ => errW J σ w (rotation J q.2 (Q q.1))) := by
  have ht : Continuous (fun q : ℝ × ℝ => Complex.I * ((q.2 : ℝ) : ℂ)) :=
    continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)
  have hr : Continuous (fun q : ℝ × ℝ => rotation J q.2 (Q q.1)) := by
    simp only [rotation_flow]
    exact (((flow_cont J).comp ht).mul (hQ.comp continuous_fst)).mul ((flow_cont J).comp ht.neg)
  simp only [errW, gam]
  exact (hr.mul continuous_const).sub (continuous_const.mul ((continuous_const.mul hr).mul
    continuous_const))

theorem err_meas {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℝ} (hp : 1 < p) {Q : ℝ → Op ι}
    (hQ : Continuous Q) (J σ : Op ι) (w : ℂ) :
    Measurable (fun q : ℝ × ℝ => ENNReal.ofReal (sn p (errW J σ w (rotation J q.2 (Q q.1))) ^ 2)) :=
  ENNReal.measurable_ofReal.comp ((((sn_cont hp).comp (err_cont hQ J σ w)).pow 2).measurable)

variable {h : Interaction d} {β : ℝ} {bd : Bounds} {F : Tests d} {σ : Op (𝒜 × Config d)}

/-- The pointwise observation bound for the time row. -/
theorem obs_time {b : ℝ} (hb : 0 < b) {s p N : ℝ} (hN : 0 < N)
    (Y : (Σ x : S, Labels d x) → Op (𝒜 × Config d))
    (hY : ∀ W : (Σ x : S, Labels d x) → Op (𝒜 × Config d), ‖∑ j, trace (W j * Y j)‖ ≤ vnorm p W)
    (G : ℝ → ℂ) (hG : ∀ u, ∑ j, trace (letterVec 𝒜 h β F σ s u j * Y j) = N * G u) (t l : ℝ) :
    N ^ 2 * (‖gaussP b‖⁻¹ * ‖Scan.scan (1 / (4 * b)) G (t + l / β) ((-1/4 : ℝ) / (2 * b))‖) ^ 2 ≤
      ∑ j : (Σ x : S, Labels d x), sn p (errW (jointGen 𝒜 h β) σ (s : ℂ)
        (rotation (jointGen 𝒜 h β) t (jointLetter (𝒜 := 𝒜) (.time b hb) β (energy h) F j.1 j.2 l)))
          ^ 2 := by
  set c : ℂ := ((-1/4 : ℝ) : ℂ) + ((l / β : ℝ) : ℂ) * Complex.I
  have hm : ∀ ω : ℝ, (fun x => mult β l x (.time b hb)) ω =
      ∫ v : ℝ, gaussG b c v * Complex.exp (Complex.I * v * ω) := fun ω => by
    rw [← gauss_fourier hb c ω]
    simp only [mult, c]
    congr 1
    push_cast
    ring
  have hpair := pair_sum (𝒜 := 𝒜) (energy_herm h β) (gauss_integrable hb c) hm σ Y (s : ℂ) t
    (fun j => letter F j.1 j.2)
  set E : (Σ x : S, Labels d x) → Op (𝒜 × Config d) := fun j => errW (jointGen 𝒜 h β) σ (s : ℂ)
    (rotation (jointGen 𝒜 h β) t (jointLetter (𝒜 := 𝒜) (.time b hb) β (energy h) F j.1 j.2 l))
  have hE : ∑ j, trace (E j * Y j) =
      (N : ℂ) * gaussG b c (l / β) * Scan.scan (1 / (4 * b)) G (t + l / β) ((-1/4 : ℝ) / (2 * b)) := by
    change ∑ j, trace (errW (withSystem 𝒜 (β • energy h)) σ (s : ℂ)
      (rotation (withSystem 𝒜 (β • energy h)) t (withSystem 𝒜 (adCalc (β • energy h)
        (fun x => mult β l x (.time b hb)) (letter F j.1 j.2)))) * Y j) = _
    rw [hpair]
    have e : ∀ v, gaussG b c v * ∑ j, trace (errW (withSystem 𝒜 (β • energy h)) σ (s : ℂ)
        (rotation (withSystem 𝒜 (β • energy h)) (t + v) (withSystem 𝒜 (letter F j.1 j.2))) * Y j) =
        ((N : ℂ) * gaussG b c v) * G (t + v) := fun v => by
      rw [show ∑ j, trace (errW (withSystem 𝒜 (β • energy h)) σ (s : ℂ)
        (rotation (withSystem 𝒜 (β • energy h)) (t + v) (withSystem 𝒜 (letter F j.1 j.2))) * Y j) =
          ∑ j, trace (letterVec 𝒜 h β F σ s (t + v) j * Y j) from rfl, hG]
      ring
    simp_rw [e]
    exact gauss_scan hb (-1/4) (l / β) (N : ℂ) G t
  have hn : N * ‖gaussP b‖⁻¹ * ‖Scan.scan (1 / (4 * b)) G (t + l / β) ((-1/4 : ℝ) / (2 * b))‖ ≤
      vnorm p E := by
    refine le_trans ?_ (hY E)
    rw [hE, norm_mul, norm_mul, gauss_center hb, norm_div]
    simp only [Complex.norm_real, Real.norm_eq_abs, Real.abs_exp, abs_of_pos hN]
    have hg := gaussP_norm_pos hb
    have h1 : ‖gaussP b‖⁻¹ ≤ Real.exp ((-1/4 : ℝ) ^ 2 / (4 * b)) / ‖gaussP b‖ := by
      rw [div_eq_mul_inv]
      exact le_mul_of_one_le_left (inv_nonneg.mpr hg.le) (Real.one_le_exp (by positivity))
    have := norm_nonneg (Scan.scan (1 / (4 * b)) G (t + l / β) ((-1/4 : ℝ) / (2 * b)))
    gcongr
  have hv := vnorm_sq p E
  have h0 : 0 ≤ N * ‖gaussP b‖⁻¹ *
      ‖Scan.scan (1 / (4 * b)) G (t + l / β) ((-1/4 : ℝ) / (2 * b))‖ := by positivity
  calc _ = (N * ‖gaussP b‖⁻¹ *
        ‖Scan.scan (1 / (4 * b)) G (t + l / β) ((-1/4 : ℝ) / (2 * b))‖) ^ 2 := by ring
    _ ≤ vnorm p E ^ 2 := pow_le_pow_left₀ h0 hn 2
    _ = _ := hv

/-- The pointwise observation bound for the frequency row (bare Gaussian letters). -/
theorem obs_freq {b : ℝ} (hb : 0 < b) {s p N : ℝ} (hN : 0 < N)
    (Y : (Σ x : S, Labels d x) → Op (𝒜 × Config d))
    (hY : ∀ W : (Σ x : S, Labels d x) → Op (𝒜 × Config d), ‖∑ j, trace (W j * Y j)‖ ≤ vnorm p W)
    (G : ℝ → ℂ) (hG : ∀ u, ∑ j, trace (letterVec 𝒜 h β F σ s u j * Y j) = N * G u) (t l : ℝ) :
    N ^ 2 * (‖gaussP b‖⁻¹ * ‖Scan.scan (1 / (4 * b)) G (t + 0) ((2 * b * β * l : ℝ) / (2 * b))‖) ^ 2 ≤
      ∑ j : (Σ x : S, Labels d x), sn p (errW (jointGen 𝒜 h β) σ (s : ℂ)
        (rotation (jointGen 𝒜 h β) t (freqLetter (𝒜 := 𝒜) b β l (energy h) F j.1 j.2))) ^ 2 := by
  set c : ℂ := ((2 * b * β * l : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I
  set κ : ℂ := ((Real.exp (-(b * β ^ 2 * l ^ 2)) : ℝ) : ℂ)
  have hm : ∀ ω : ℝ, (fun ω => ((Real.exp (-b * (ω - β * l) ^ 2) : ℝ) : ℂ)) ω =
      ∫ v : ℝ, (κ * gaussG b c v) * Complex.exp (Complex.I * v * ω) := fun ω => by
    simp_rw [mul_assoc κ]
    rw [integral_const_mul, ← gauss_fourier hb c ω]
    simp only [κ, c, ofReal_exp]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hpair := pair_sum (𝒜 := 𝒜) (energy_herm h β) ((gauss_integrable hb c).const_mul κ) hm σ Y
    (s : ℂ) t (fun j => letter F j.1 j.2)
  set E : (Σ x : S, Labels d x) → Op (𝒜 × Config d) := fun j => errW (jointGen 𝒜 h β) σ (s : ℂ)
    (rotation (jointGen 𝒜 h β) t (freqLetter (𝒜 := 𝒜) b β l (energy h) F j.1 j.2))
  have hE : ∑ j, trace (E j * Y j) = ((N : ℂ) * κ) * gaussG b c 0 *
      Scan.scan (1 / (4 * b)) G (t + 0) ((2 * b * β * l : ℝ) / (2 * b)) := by
    change ∑ j, trace (errW (withSystem 𝒜 (β • energy h)) σ (s : ℂ)
      (rotation (withSystem 𝒜 (β • energy h)) t (withSystem 𝒜 (adCalc (β • energy h)
        (fun ω => ((Real.exp (-b * (ω - β * l) ^ 2) : ℝ) : ℂ)) (letter F j.1 j.2)))) * Y j) = _
    rw [hpair]
    have e : ∀ v, (κ * gaussG b c v) * ∑ j, trace (errW (withSystem 𝒜 (β • energy h)) σ (s : ℂ)
        (rotation (withSystem 𝒜 (β • energy h)) (t + v) (withSystem 𝒜 (letter F j.1 j.2))) * Y j) =
        (((N : ℂ) * κ) * gaussG b c v) * G (t + v) := fun v => by
      rw [show ∑ j, trace (errW (withSystem 𝒜 (β • energy h)) σ (s : ℂ)
        (rotation (withSystem 𝒜 (β • energy h)) (t + v) (withSystem 𝒜 (letter F j.1 j.2))) * Y j) =
          ∑ j, trace (letterVec 𝒜 h β F σ s (t + v) j * Y j) from rfl, hG]
      ring
    simp_rw [e]
    exact gauss_scan hb (2 * b * β * l) 0 ((N : ℂ) * κ) G t
  have hn : N * ‖gaussP b‖⁻¹ *
      ‖Scan.scan (1 / (4 * b)) G (t + 0) ((2 * b * β * l : ℝ) / (2 * b))‖ ≤ vnorm p E := by
    refine le_trans (le_of_eq ?_) (hY E)
    rw [hE, norm_mul, norm_mul, norm_mul, gauss_center hb, norm_div]
    simp only [κ, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp, abs_of_pos hN]
    have hb0 : b ≠ 0 := hb.ne'
    have hx : Real.exp (-(b * β ^ 2 * l ^ 2)) * Real.exp ((2 * b * β * l) ^ 2 / (4 * b)) = 1 := by
      rw [← Real.exp_add, show -(b * β ^ 2 * l ^ 2) + (2 * b * β * l) ^ 2 / (4 * b) = 0 by
        field_simp; ring, Real.exp_zero]
    have he : Real.exp (-(b * β ^ 2 * l ^ 2)) * (Real.exp ((2 * b * β * l) ^ 2 / (4 * b)) /
        ‖gaussP b‖) = ‖gaussP b‖⁻¹ := by
      rw [← mul_div_assoc, hx, one_div]
    rw [mul_assoc N (Real.exp _), he]
  have hv := vnorm_sq p E
  have h0 : 0 ≤ N * ‖gaussP b‖⁻¹ *
      ‖Scan.scan (1 / (4 * b)) G (t + 0) ((2 * b * β * l : ℝ) / (2 * b))‖ := by
    have := gaussP_norm_pos hb
    positivity
  calc _ = (N * ‖gaussP b‖⁻¹ *
        ‖Scan.scan (1 / (4 * b)) G (t + 0) ((2 * b * β * l : ℝ) / (2 * b))‖) ^ 2 := by ring
    _ ≤ vnorm p E ^ 2 := pow_le_pow_left₀ h0 hn 2
    _ = _ := hv

end Barrier.Production
