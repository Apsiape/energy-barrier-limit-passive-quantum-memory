import Barrier.LetterNorm
import Barrier.StripFinal
import Barrier.PulseBudget

/-! Lemma 4.4 at one letter, label and time. The strip interpolation applied to α_t(Ĵ) bounds
‖E_s(α_t Ĵ)‖_{1/s}² by C (filter size · ‖letter‖)^{2−4s} times the 2s-th power of the
middle-line integral ∫ e^{−3π|y|} ‖E_{1/2+iy}(α_t Ĵ)‖₂² dy, with C depending only on s. That
integral is a finite Bochner integral and equals the lower integral of `line_tests`. -/

noncomputable section
open Matrix MeasureTheory Filter Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder ENNReal
open TwoD TwoD.B
namespace Barrier.Production
set_option linter.unusedSectionVars false

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem rotation_norm {K : Op ι} (hk : K.IsHermitian) (t : ℝ) (A : Op ι) :
    ‖rotation K t A‖ = ‖A‖ := by
  let U : unitary (Op ι) := ⟨flow K (Complex.I * t), flow_unitary hk (by simp)⟩
  let V : unitary (Op ι) := ⟨flow K (-(Complex.I * t)), flow_unitary hk (by simp)⟩
  rw [rotation_flow, CStarRing.norm_mul_coe_unitary _ V, CStarRing.norm_coe_unitary_mul U]

theorem errSq_shift (J σ Q : Op ι) (t y : ℝ) :
    errSq J σ Q y (t + y/2) = hsSq (errW J σ (edgePoint y) (rotation J t Q)) := by
  rw [errSq, add_sub_cancel_right]
  rfl

theorem errSq_bounded [Nonempty ι] {J : Op ι} (hJ : J.IsHermitian) (σ Q : Op ι) (t : ℝ) :
    ∃ M : ℝ, ∀ y, errSq J σ Q y (t + y/2) ≤ M := by
  obtain ⟨C, hC0, hC⟩ := errW_strip (σ := σ) hJ (rotation J t Q)
  refine ⟨(Fintype.card ι * C) ^ 2, fun y => ?_⟩
  have hnn := errSq_nonneg J σ Q y (t + y/2)
  rw [errSq_shift] at hnn ⊢
  have hw : (edgePoint y).re ∈ Icc (0:ℝ) (1/2) := by
    show (1/2 : ℝ) ∈ Icc (0:ℝ) (1/2)
    constructor <;> norm_num
  have h1 := hs_le_card (errW J σ (edgePoint y) (rotation J t Q))
  have h2 := hC (edgePoint y) hw
  rw [← Real.sq_sqrt hnn]
  have h0 : 0 ≤ Real.sqrt (hsSq (errW J σ (edgePoint y) (rotation J t Q))) := Real.sqrt_nonneg _
  calc Real.sqrt (hsSq (errW J σ (edgePoint y) (rotation J t Q))) ^ 2
      ≤ (Fintype.card ι * ‖errW J σ (edgePoint y) (rotation J t Q)‖) ^ 2 :=
        pow_le_pow_left₀ h0 h1 2
    _ ≤ (Fintype.card ι * C) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)) 2

theorem line_integrable [Nonempty ι] {J : Op ι} (hJ : J.IsHermitian) (σ Q : Op ι) (t : ℝ) :
    Integrable (fun y => Real.exp (-(3 * Real.pi) * |y|) * errSq J σ Q y (t + y/2)) := by
  obtain ⟨M, hM⟩ := errSq_bounded hJ σ Q t
  have hc : Continuous (fun y => errSq J σ Q y (t + y/2)) :=
    (errSq_cont J σ Q).comp (f := fun y : ℝ => (y, t + y/2)) (by fun_prop)
  have he : Continuous (fun y : ℝ => Real.exp (-(3 * Real.pi) * |y|)) := by fun_prop
  refine (exp_abs_integrable.mul_const M).mono' (he.mul hc).aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (errSq_nonneg _ _ _ _ _))]
  exact mul_le_mul_of_nonneg_left (hM y) (Real.exp_pos _).le

theorem line_lintegral [Nonempty ι] {J : Op ι} (hJ : J.IsHermitian) (σ Q : Op ι) (t : ℝ) :
    ∫⁻ y, ENNReal.ofReal (Real.exp (-(3 * Real.pi) * |y|) * errSq J σ Q y (t + y/2)) =
      ENNReal.ofReal (∫ y, Real.exp (-(3 * Real.pi) * |y|) * errSq J σ Q y (t + y/2)) :=
  (ofReal_integral_eq_lintegral_ofReal (line_integrable hJ σ Q t)
    (Eventually.of_forall fun _ => mul_nonneg (Real.exp_pos _).le (errSq_nonneg _ _ _ _ _))).symm

/-- Lemma 4.4 at one letter, label and time, with C depending only on s. -/
theorem letter_point {s : ℝ} (hs0 : 0 < s) (hs : s < 1/2) : ∃ C : ℝ, 0 < C ∧
    ∀ (S : Type) [Fintype S] [DecidableEq S] (d : Sites S) (𝒜 : Type) [Fintype 𝒜]
      [DecidableEq 𝒜] (f : FilterData) (β : ℝ) (H : Alg d) (F : Tests d) (x : S)
      (j : Labels d x) (l t : ℝ) (σ : Op (𝒜 × Config d)), (β • H).IsHermitian → σ.PosDef →
      Schatten.sn (1/s) (errW (withSystem 𝒜 (β • H)) σ (s : ℂ)
          (rotation (withSystem 𝒜 (β • H)) t (jointLetter f β H F x j l))) ^ 2 ≤
        C * (filterSize f l * ‖letter F x j‖) ^ (2 - 4*s) *
          (∫ y, Real.exp (-(3 * Real.pi) * |y|) *
            errSq (withSystem 𝒜 (β • H)) σ (jointLetter f β H F x j l) y (t + y/2)) ^ (2*s) := by
  obtain ⟨C, hC, hC'⟩ := strip_interpolation s hs0 hs
  refine ⟨C, hC, fun S _ _ d 𝒜 _ _ f β H F x j l t σ hk hσ => ?_⟩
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

end Barrier.Production
