import Barrier.Distance
import Barrier.Purification

noncomputable section
open Matrix TwoD
open scoped Classical ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace Barrier
open SquareTrace
set_option linter.unusedSectionVars false
variable {A B E : Type} [Fintype A] [Fintype B] [Fintype E]
  [DecidableEq A] [DecidableEq B] [DecidableEq E]

def fidelity (ρ σ : Op A) := traceNorm (CFC.sqrt ρ * CFC.sqrt σ)
def purified (ρ σ : Op A) := Real.sqrt (1 - fidelity ρ σ ^ 2)

theorem sqrt_adj (ρ : Op A) : (CFC.sqrt ρ)ᴴ = CFC.sqrt ρ :=
  (CFC.sqrt_nonneg ρ).posSemidef.isHermitian.eq

theorem traceNorm_root (X : Op A) : traceNorm X = (trace (CFC.sqrt (Xᴴ * X))).re := by
  rw [CFC.sqrt_eq_real_sqrt _ (posSemidef_conjTranspose_mul_self _).nonneg,
    cfcₙ_eq_cfc Real.continuous_sqrt.continuousOn Real.sqrt_zero]
  rfl

/-- Restrict a padded coisometry to its first block. -/
theorem gram_split {V : Matrix A B ℂ} {W : Matrix A E ℂ} (h : V * Vᴴ = W * Wᴴ) :
    ∃ (U : Matrix B E ℂ) (D : Op B), U * Uᴴ + D * Dᴴ = 1 ∧ V * U = W ∧ V * D = 0 := by
  obtain ⟨T,ht,he⟩ := gram_coisometry h
  let U : Matrix B E ℂ := Matrix.of fun i j => T i (Sum.inl j)
  let D : Op B := Matrix.of fun i j => T i (Sum.inr j)
  have hT : T = fromCols U D := by
    ext i (j|j) <;> rfl
  rw [hT, conjTranspose_fromCols_eq_fromRows_conjTranspose, fromCols_mul_fromRows] at ht
  rw [hT, mul_fromCols] at he
  exact ⟨U,D,ht,fromCols_inj he⟩

theorem polar_data (X : Op A) :
    let Y := CFC.sqrt (Xᴴ * X)
    ∃ U D : Op A, U * Uᴴ + D * Dᴴ = 1 ∧ X = Uᴴ * Y ∧ Y = Xᴴ * Uᴴ ∧ ‖U‖ ≤ 1 := by
  let Y := CFC.sqrt (Xᴴ * X)
  have hy : Yᴴ = Y := sqrt_adj _
  have hg : Y * Yᴴ = Xᴴ * (Xᴴ)ᴴ := by
    rw [hy,conjTranspose_conjTranspose]
    exact CFC.sqrt_mul_sqrt_self _ (posSemidef_conjTranspose_mul_self _).nonneg
  obtain ⟨U,D,ht,hu,hd⟩ := gram_split hg
  refine ⟨U,D,ht,?_,?_,?_⟩
  · have he := congrArg Matrix.conjTranspose hu
    rw [conjTranspose_mul, hy, conjTranspose_conjTranspose] at he
    exact he.symm
  · have he := congrArg (fun M => Y * M) ht
    rw [Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hu, hd, Matrix.zero_mul,
      add_zero, Matrix.mul_one] at he
    exact he.symm
  · rw [← Matrix.l2_opNorm_conjTranspose]
    apply norm_of_gram _ _ zero_le_one
    rw [conjTranspose_conjTranspose,one_pow,one_smul]
    exact (le_add_of_nonneg_right (posSemidef_self_mul_conjTranspose D).nonneg).trans_eq ht

theorem real_trace_adj (X : Op A) : (trace Xᴴ).re = (trace X).re := by
  rw [trace_conjTranspose]
  rfl

theorem traceNorm_dual (X : Op A) :
    IsGreatest {r : ℝ | ∃ U : Op A, ‖U‖ ≤ 1 ∧ r = (trace (X*U)).re} (traceNorm X) := by
  let Y := CFC.sqrt (Xᴴ * X)
  obtain ⟨U,D,ht,hx,hy,hn⟩ := polar_data X
  have he : traceNorm X = (trace Y).re := traceNorm_root _
  constructor
  · refine ⟨U, hn, he.trans ?_⟩
    change Y = Xᴴ * Uᴴ at hy
    rw [hy, ← conjTranspose_mul, real_trace_adj, trace_mul_comm]
  · rintro r ⟨V,hv,rfl⟩
    have hm : ‖V * Uᴴ‖ ≤ 1 :=
      (norm_mul_le _ _).trans (by rw [Matrix.l2_opNorm_conjTranspose]; exact (mul_le_of_le_one_right (norm_nonneg _) hn).trans hv)
    have hpos := (CFC.sqrt_nonneg (Xᴴ * X)).posSemidef
    have hb := traceNorm_test hpos.isHermitian hm
    rw [traceNorm_psd hpos] at hb
    rw [he, hx, trace_mul_cycle, trace_mul_cycle]
    rw [← Matrix.mul_assoc] at hb
    exact (le_abs_self _).trans hb

theorem traceNorm_pos (X : Op A) : 0 ≤ traceNorm X := by
  rw [traceNorm_root]
  exact (Complex.nonneg_iff.mp (CFC.sqrt_nonneg _).posSemidef.trace_nonneg).1

theorem traceNorm_adj (X : Op A) : traceNorm Xᴴ = traceNorm X := by
  have h (Y : Op A) : traceNorm Yᴴ ≤ traceNorm Y := by
    obtain ⟨U,hu,he⟩ := (traceNorm_dual Yᴴ).1
    apply (traceNorm_dual Y).2
    refine ⟨Uᴴ,by rwa [Matrix.l2_opNorm_conjTranspose],?_⟩
    rw [he, ← real_trace_adj (Yᴴ * U), conjTranspose_mul, conjTranspose_conjTranspose, trace_mul_comm]
  exact le_antisymm (h X) (by simpa using h Xᴴ)

theorem fidelity_symm (ρ σ : Op A) : fidelity ρ σ = fidelity σ ρ := by
  unfold fidelity
  rw [← traceNorm_adj, conjTranspose_mul, sqrt_adj, sqrt_adj]

end Barrier
