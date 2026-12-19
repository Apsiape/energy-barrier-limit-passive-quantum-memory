import Barrier.LineTests
import Barrier.WeightedInterpolation

/-! The short-power tests are Schatten norms of the error E_s at s = 1/p, and the error is
bounded on the imaginary axis. `StripInterpolation` states the single-operator interpolation
of Lemma 4.4 (second part) that remains to be proved: the error at s is controlled by the left
edge and the weighted L² norm of the error on the middle line. -/

noncomputable section
open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open TwoD TwoD.B
namespace Barrier.Production
set_option linter.unusedSectionVars false

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem boltz_flow (K : Op ι) (r : ℝ) : boltz r K = flow K (-(r : ℂ)) := by
  rw [boltz, flow, ← Complex.coe_smul]
  push_cast
  ring_nf

/-- A test at power p is the Schatten p-norm of the error at s = 1/p. -/
theorem weighted_errW [Nonempty ι] {ρ : Op ι} (hρ : ρ.PosDef) {p : ℝ} (K A : Op ι) :
    Schatten.weighted p K (bracket A (Schatten.target p K ρ)) =
      Schatten.sn p (errW K ρ ((1/p : ℝ) : ℂ) A) := by
  have hi : flow K ((1/p : ℝ) : ℂ) * flow K (-((1/p : ℝ) : ℂ)) = 1 := by
    rw [← flow_add, add_neg_cancel, flow_zero]
  unfold Schatten.weighted Schatten.target
  rw [Schatten.pp_flow hρ, boltz_flow, boltz_flow, Complex.ofReal_neg, neg_neg]
  congr 1
  simp only [bracket, errW, gam, mpow, Matrix.sub_mul, Matrix.mul_assoc, hi, Matrix.mul_one]

/-- The joint tests are the summed squares of the joint errors at s = 1/p. -/
theorem jointTests_errW {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
    {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Nonempty (𝒜 × Config d)] {ρ : Op (𝒜 × Config d)}
    (hρ : ρ.PosDef) (p : ℝ)
    (F : Tests d) (K : Alg d) :
    Ancilla.jointTests p F K ρ = ∑ x, ∑ k, Schatten.sn p
      (errW ((1 : Op 𝒜) ⊗ₖ K) ρ ((1/p : ℝ) : ℂ) ((1 : Op 𝒜) ⊗ₖ letter F x k)) ^ 2 := by
  unfold Ancilla.jointTests Ancilla.squareTests
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun k _ => ?_
  rw [weighted_errW hρ]

/-- The left edge: on the imaginary axis the error is a difference of two unitary
conjugates and is bounded by twice the operator. -/
theorem errW_left {K σ : Op ι} (hk : K.IsHermitian) (A : Op ι) (y : ℝ) :
    ‖errW K σ ((y : ℂ) * Complex.I) A‖ ≤ 2 * ‖A‖ := by
  have hz : ((y : ℂ) * Complex.I).re = 0 := by simp
  have hz' : (-((y : ℂ) * Complex.I)).re = 0 := by simp
  have hu := Thermal.Visible.unitary_bound (flow_unitary (log_herm σ) hz)
  have hv := Thermal.Visible.unitary_bound (flow_unitary hk hz)
  have hw := Thermal.Visible.unitary_bound (flow_unitary hk hz')
  unfold errW gam mpow
  calc ‖A * flow (QIT.mlog σ) ((y : ℂ) * Complex.I) - flow (QIT.mlog σ) ((y : ℂ) * Complex.I) *
        (flow K ((y : ℂ) * Complex.I) * A * flow K (-((y : ℂ) * Complex.I)))‖
      ≤ ‖A * flow (QIT.mlog σ) ((y : ℂ) * Complex.I)‖ + ‖flow (QIT.mlog σ) ((y : ℂ) * Complex.I) *
        (flow K ((y : ℂ) * Complex.I) * A * flow K (-((y : ℂ) * Complex.I)))‖ := norm_sub_le _ _
    _ ≤ ‖A‖ * 1 + 1 * (1 * ‖A‖ * 1) := by
        gcongr
        · exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hu (norm_nonneg _))
        · refine (norm_mul_le _ _).trans (mul_le_mul hu ?_ (norm_nonneg _) zero_le_one)
          refine (norm_mul_le _ _).trans (mul_le_mul ?_ hw (norm_nonneg _) (by positivity))
          exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hv (norm_nonneg _))
    _ = 2 * ‖A‖ := by ring

/-- The single-operator interpolation of Lemma 4.4 (second part), to be proved next: for
0 < s < 1/2 the Schatten 1/s norm of the error at s is bounded by the left-edge constant and
the weighted mean square of the error on the middle line, with weight e^{-3π|y|}. -/
def StripInterpolation : Prop :=
  ∀ s : ℝ, 0 < s → s < 1/2 → ∃ C : ℝ, 0 < C ∧
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (K σ A : Op ι), K.IsHermitian → σ.PosDef →
      Schatten.sn (1/s) (errW K σ (s : ℂ) A) ^ 2 ≤
        C * ‖A‖ ^ (2 - 4*s) * (∫ y, Real.exp (-(3 * Real.pi) * |y|) *
          (trace ((errW K σ (edgePoint y) A)ᴴ * errW K σ (edgePoint y) A)).re) ^ (2*s)

end Barrier.Production
