import Barrier.FreqFactor

/-! Regularity of the middle-line integral of Lemma 4.4 in the label and the time. The strip
error is bounded linearly in the operator, uniformly on the strip, so the error squares of the
filtered letters are bounded uniformly in (l, t); for the time filter the middle-line integral
I(l, t) = ∫ e^{−3π|y|} ‖E_{1/2+iy}(α_t Ĵ_l)‖₂² dy is jointly continuous. -/

noncomputable section
open Matrix MeasureTheory Filter Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder ENNReal
open TwoD TwoD.B
namespace Barrier.Production
open Schatten
set_option linter.unusedSectionVars false

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem errW_strip_lin [Nonempty ι] {K : Op ι} (hk : K.IsHermitian) (σ : Op ι) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : Op ι) (w : ℂ), w.re ∈ Set.Icc (0:ℝ) (1/2) →
      ‖errW K σ w A‖ ≤ C * ‖A‖ := by
  obtain ⟨b1, hb1⟩ := (flow_strip (log_herm σ)).bound
  obtain ⟨b2, hb2⟩ := (flow_strip hk).bound
  obtain ⟨b3, hb3⟩ := (flow_strip hk.neg).bound
  have h0 : 0 ≤ b1 := (norm_nonneg _).trans (hb1 0 (by simp))
  have h2 : 0 ≤ b2 := (norm_nonneg _).trans (hb2 0 (by simp))
  have h3 : 0 ≤ b3 := (norm_nonneg _).trans (hb3 0 (by simp))
  refine ⟨b1 + b1 * (b2 * b3), by positivity, fun A w hw => ?_⟩
  have e1 := hb1 w hw
  have e2 := hb2 w hw
  have e3 : ‖flow K (-w)‖ ≤ b3 := by rw [← flow_neg]; exact hb3 w hw
  have hb : ‖errW K σ w A‖ ≤ ‖A‖ * b1 + b1 * (b2 * ‖A‖ * b3) := by
    unfold errW gam mpow
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left e1 (norm_nonneg _))
    · refine (norm_mul_le _ _).trans (mul_le_mul e1 ?_ (norm_nonneg _) h0)
      refine (norm_mul_le _ _).trans (mul_le_mul ?_ e3 (norm_nonneg _) (by positivity))
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right e2 (norm_nonneg _))
  exact hb.trans_eq (by ring)

/-- The middle-line error square is bounded by (|ι| C ‖Q‖)², uniformly in y and t. -/
theorem errSq_uniform [Nonempty ι] {J : Op ι} (hJ : J.IsHermitian) (σ : Op ι) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Q : Op ι) (y t : ℝ),
      errSq J σ Q y (t + y/2) ≤ (Fintype.card ι * C * ‖Q‖) ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := errW_strip_lin hJ σ
  refine ⟨C, hC0, fun Q y t => ?_⟩
  have hnn := errSq_nonneg J σ Q y (t + y/2)
  rw [errSq_shift] at hnn ⊢
  have hw : (edgePoint y).re ∈ Icc (0:ℝ) (1/2) := by
    show (1/2 : ℝ) ∈ Icc (0:ℝ) (1/2)
    constructor <;> norm_num
  have h1 := hs_le_card (errW J σ (edgePoint y) (rotation J t Q))
  have h2 := hC (rotation J t Q) (edgePoint y) hw
  rw [rotation_norm hJ] at h2
  rw [← Real.sq_sqrt hnn]
  have h0 : 0 ≤ Real.sqrt (hsSq (errW J σ (edgePoint y) (rotation J t Q))) := Real.sqrt_nonneg _
  calc Real.sqrt (hsSq (errW J σ (edgePoint y) (rotation J t Q))) ^ 2
      ≤ (Fintype.card ι * ‖errW J σ (edgePoint y) (rotation J t Q)‖) ^ 2 :=
        pow_le_pow_left₀ h0 h1 2
    _ ≤ (Fintype.card ι * (C * ‖Q‖)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)) 2
    _ = (Fintype.card ι * C * ‖Q‖) ^ 2 := by ring

theorem errSq_param_cont (J σ : Op ι) {Q : ℝ → Op ι} (hQ : Continuous Q) (y : ℝ) :
    Continuous fun p : ℝ × ℝ => errSq J σ (Q p.1) y (p.2 + y/2) := by
  have hr : Continuous (fun p : ℝ × ℝ => rotation J p.2 (Q p.1)) := by
    simp only [rotation_flow]
    have hs : Continuous (fun p : ℝ × ℝ => ((p.2 : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp continuous_snd
    exact (((flow_cont J).comp (continuous_const.mul hs)).mul (hQ.comp continuous_fst)).mul
      ((flow_cont J).comp (continuous_const.mul hs).neg)
  have hg : Continuous (fun p : ℝ × ℝ => gam J (edgePoint y) (rotation J p.2 (Q p.1))) := by
    simp only [gam]
    exact (continuous_const.mul hr).mul continuous_const
  have hE : Continuous (fun p : ℝ × ℝ => errW J σ (edgePoint y) (rotation J p.2 (Q p.1))) := by
    simp only [errW]
    exact (hr.mul continuous_const).sub (continuous_const.mul hg)
  have he : (fun p : ℝ × ℝ => errSq J σ (Q p.1) y (p.2 + y/2)) =
      fun p => (trace ((errW J σ (edgePoint y) (rotation J p.2 (Q p.1)))ᴴ *
        errW J σ (edgePoint y) (rotation J p.2 (Q p.1)))).re := by
    funext p
    rw [errSq_shift]
    rfl
  rw [he]
  exact Complex.continuous_re.comp ((hE.matrix_conjTranspose.mul hE).matrix_trace)

/-- The middle-line integral is jointly continuous in the label and the time for a continuous
family of operators with bounded norm. -/
theorem line_param_cont [Nonempty ι] {J : Op ι} (hJ : J.IsHermitian) (σ : Op ι) {Q : ℝ → Op ι}
    (hQ : Continuous Q) {B : ℝ} (hB : ∀ l, ‖Q l‖ ≤ B) :
    Continuous fun p : ℝ × ℝ =>
      ∫ y, Real.exp (-(3 * Real.pi) * |y|) * errSq J σ (Q p.1) y (p.2 + y/2) := by
  obtain ⟨C, hC0, hC⟩ := errSq_uniform hJ σ
  set M := (Fintype.card ι * C * B) ^ 2
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hM : ∀ (l y t : ℝ), errSq J σ (Q l) y (t + y/2) ≤ M := fun l y t =>
    (hC (Q l) y t).trans (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left (hB l) (by positivity)) 2)
  have he : Continuous (fun y : ℝ => Real.exp (-(3 * Real.pi) * |y|)) := by fun_prop
  refine continuous_of_dominated (bound := fun y => Real.exp (-(3 * Real.pi) * |y|) * M)
    (fun p => ?_) (fun p => Eventually.of_forall fun y => ?_)
    (exp_abs_integrable.mul_const M) (Eventually.of_forall fun y => ?_)
  · have hc : Continuous (fun y => errSq J σ (Q p.1) y (p.2 + y/2)) :=
      (errSq_cont J σ (Q p.1)).comp (f := fun y : ℝ => (y, p.2 + y/2)) (by fun_prop)
    exact (he.mul hc).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (errSq_nonneg _ _ _ _ _))]
    exact mul_le_mul_of_nonneg_left (hM p.1 y p.2) (Real.exp_pos _).le
  · exact continuous_const.mul (errSq_param_cont J σ hQ y)

variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
variable {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜]

/-- The bare Gaussian letters are bounded by the letter. -/
theorem freqLetter_norm (b : ℝ) (hb : 0 < b) (β l : ℝ) {H : Alg d} (hk : (β • H).IsHermitian)
    (F : Tests d) (x : S) (j : Labels d x) :
    ‖freqLetter (𝒜 := 𝒜) b β l H F x j‖ ≤ ‖letter F x j‖ := by
  have h := gauss_calc hk hb ((Real.exp (-(b * β ^ 2 * l ^ 2)) : ℝ) : ℂ)
    ((2 * b * β * l : ℝ) : ℂ) (m := fun ω => ((Real.exp (-b * (ω - β * l) ^ 2) : ℝ) : ℂ))
    (fun ω => by
      simp only [Complex.ofReal_exp]
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring) (letter F x j)
  have hb0 : b ≠ 0 := hb.ne'
  rw [Complex.norm_of_nonneg (Real.exp_pos _).le, Complex.ofReal_re, ← Real.exp_add,
    show -(b * β ^ 2 * l ^ 2) + (2 * b * β * l) ^ 2 / (4 * b) = 0 by field_simp; ring,
    Real.exp_zero, one_mul] at h
  exact (NonUnitalStarAlgHom.norm_apply_le (QIT.oneKron (X := 𝒜) (Y := Config d)) _).trans h

/-- For the time filter the middle-line integral is jointly continuous in (l, t). -/
theorem time_line_cont [Nonempty 𝒜] {b : ℝ} (hb : 0 < b) {β : ℝ} {H : Alg d}
    (hk : (β • H).IsHermitian) (σ : Op (𝒜 × Config d)) (F : Tests d) (x : S) (j : Labels d x) :
    Continuous fun p : ℝ × ℝ => ∫ y, Real.exp (-(3 * Real.pi) * |y|) *
      errSq (withSystem 𝒜 (β • H)) σ (jointLetter (𝒜 := 𝒜) (.time b hb) β H F x j p.1) y
        (p.2 + y/2) := by
  have := config_ne d
  exact line_param_cont (Q := fun l => jointLetter (𝒜 := 𝒜) (.time b hb) β H F x j l)
    (B := Real.exp (1 / (64 * b)) * ‖letter F x j‖) (herm_system 𝒜 hk) σ
    (jointLetter_time_cont hb hk F x j)
    (fun l => jointLetter_norm (𝒜 := 𝒜) (.time b hb) β hk F x j l)

/-- For the frequency filter the middle-line integral of the bare Gaussian letters is jointly
continuous in (l, t). -/
theorem freq_line_cont [Nonempty 𝒜] {b : ℝ} (hb : 0 < b) {β : ℝ} {H : Alg d}
    (hk : (β • H).IsHermitian) (σ : Op (𝒜 × Config d)) (F : Tests d) (x : S) (j : Labels d x) :
    Continuous fun p : ℝ × ℝ => ∫ y, Real.exp (-(3 * Real.pi) * |y|) *
      errSq (withSystem 𝒜 (β • H)) σ (freqLetter (𝒜 := 𝒜) b β p.1 H F x j) y (p.2 + y/2) := by
  have := config_ne d
  exact line_param_cont (Q := fun l => freqLetter (𝒜 := 𝒜) b β l H F x j)
    (B := ‖letter F x j‖) (herm_system 𝒜 hk) σ (freqLetter_cont b hk F x j)
    (fun l => freqLetter_norm b hb β l hk F x j)

end Barrier.Production
