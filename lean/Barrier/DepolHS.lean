import Barrier.SquareTrace
import Barrier.Depolarize

/- Vectorization and norm estimates adapted from square-tori Foundation/Hilbert. -/
noncomputable section
open Matrix TwoD MeasureTheory Set Filter
open scoped Matrix.Norms.L2Operator Classical ComplexOrder MatrixOrder
namespace Barrier.Example
set_option linter.unusedSectionVars false
variable {ι S : Type} [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S]

open SquareTrace

theorem hsSq_nonneg (X : Op ι) : 0 ≤ hsSq X :=
  (Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self X).trace_nonneg).1

/-- Vectorization is continuous and complex linear. No competing matrix norms. -/
def vecHS : Op ι →L[ℂ] EuclideanSpace ℂ (ι × ι) := LinearMap.toContinuousLinearMap
  { toFun := fun A => WithLp.toLp 2 (fun p => A p.1 p.2)
    map_add' := by intro A B; rfl
    map_smul' := by intro c A; rfl }

theorem hs_entries (A : Op ι) : hsSq A = ∑ j, ∑ i, ‖A i j‖^2 := by
  simp only [hsSq, trace, diag_apply, Matrix.mul_apply, conjTranspose_apply,
    Complex.re_sum, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

theorem vecHS_norm (A : Op ι) : ‖vecHS A‖ = hs A := by
  rw [EuclideanSpace.norm_eq, Fintype.sum_prod_type, hs, hs_entries, Finset.sum_comm]
  rfl

theorem hs_sq (A : Op ι) : (hs A)^2 = hsSq A := Real.sq_sqrt (hsSq_nonneg _)
theorem hs_nn (A : Op ι) : 0 ≤ hs A := Real.sqrt_nonneg _
theorem hs_adj (A : Op ι) : hs Aᴴ = hs A := by
  unfold hs hsSq
  rw [conjTranspose_conjTranspose, trace_mul_comm]

theorem hs_add (A B : Op ι) : hs (A+B) ≤ hs A + hs B := by
  simp only [← vecHS_norm, map_add]
  exact norm_add_le _ _

theorem hs_sum {τ : Type} (s : Finset τ) (f : τ → Op ι) :
    hs (∑ i ∈ s, f i) ≤ ∑ i ∈ s, hs (f i) := by
  simp only [← vecHS_norm, map_sum]
  exact norm_sum_le _ _

theorem hs_smul (c : ℂ) (A : Op ι) : hs (c • A) = ‖c‖ * hs A := by
  rw [← vecHS_norm, map_smul, norm_smul, vecHS_norm]

theorem hs_real_smul (c : ℝ) (A : Op ι) : hs (c • A) = |c| * hs A := by
  rw [← Complex.coe_smul, hs_smul, Complex.norm_real, Real.norm_eq_abs]

theorem hs_columns (A : Op ι) : (hs A)^2 = ∑ j, ‖colHS A j‖^2 := by
  simp only [hs_sq, hs_entries, EuclideanSpace.norm_sq_eq]
  rfl

theorem hs_left (A B : Op ι) : hs (A * B) ≤ ‖A‖ * hs B := by
  apply le_of_sq_le_sq _ (mul_nonneg (norm_nonneg _) (hs_nn _))
  rw [hs_columns, mul_pow, hs_columns, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (A.l2_opNorm_mulVec (colHS B j)) 2

theorem hs_right (A B : Op ι) : hs (A * B) ≤ hs A * ‖B‖ := by
  rw [← hs_adj, conjTranspose_mul, mul_comm (hs A)]
  simpa only [Matrix.l2_opNorm_conjTranspose, hs_adj] using hs_left Bᴴ Aᴴ

theorem comm_bound (A X : Op ι) :
    hsSq (bracket A X) ≤ (2 * ‖A‖)^2 * hsSq X := by
  have h : hs (bracket A X) ≤ 2 * ‖A‖ * hs X := by
    rw [bracket,← vecHS_norm,map_sub]
    apply (norm_sub_le _ _).trans
    rw [vecHS_norm,vecHS_norm]
    linarith [hs_left A X,hs_right X A]
  have h' := pow_le_pow_left₀ (hs_nn _) h 2
  rwa [hs_sq,mul_pow,hs_sq] at h'

end Barrier.Example


