import Barrier.Hilbert
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
/-! Extracted from the released square-tori formalization, DOI 10.5281/zenodo.25365332.
Foundation/Hilbert, Foundation/Energy, Interfaces and LaneB/{Order,Kadison,Trace}.
Retain the proof bodies under a local namespace to avoid importing older targets. -/
noncomputable section
open Matrix TwoD
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier.SquareTrace
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
set_option linter.unusedSectionVars false

def mass (s : Op ι) := (trace s).re
def realDiag (e : ι → ℝ) : Op ι := diagonal fun i => (e i : ℂ)
def rotate (U : Matrix.unitaryGroup ι ℂ) := Unitary.conjStarAlgAut ℂ (Op ι) (star U)

def colHS (A : Op ι) (j : ι) : EuclideanSpace ℂ ι := WithLp.toLp 2 (fun i => A i j)

theorem col_le (A : Op ι) (j : ι) : ‖colHS A j‖ ≤ ‖A‖ := by
  let e : EuclideanSpace ℂ ι := WithLp.toLp 2 (Pi.single j 1)
  have hn : ‖e‖ = 1 := by
    simp [e]
  have he := A.l2_opNorm_mulVec e
  rw [hn, mul_one] at he
  change ‖(EuclideanSpace.equiv ι ℂ).symm (A *ᵥ Pi.single j 1)‖ ≤ _ at he
  rw [mulVec_single_one] at he
  exact he

theorem entry_le (A : Op ι) (i j : ι) : ‖A i j‖ ≤ ‖A‖ :=
  (PiLp.norm_apply_le (colHS A j) i).trans (col_le A j)

theorem rotate_diag {K : Op ι} (hk : K.IsHermitian) :
    rotate hk.eigenvectorUnitary K = realDiag hk.eigenvalues :=
  hk.conjStarAlgAut_star_eigenvectorUnitary

theorem gram_bound (X : Op ι) (t : ℝ) (h : ‖X‖ ≤ t) :
    Xᴴ * X ≤ t^2 • (1 : Op ι) := by
  have e := CStarAlgebra.norm_le_iff_le_algebraMap (Xᴴ * X) (sq_nonneg t)
    (posSemidef_conjTranspose_mul_self X).nonneg
  rw [Matrix.l2_opNorm_conjTranspose_mul_self, ← pow_two, Algebra.algebraMap_eq_smul_one] at e
  exact e.mp (pow_le_pow_left₀ (norm_nonneg _) h 2)

theorem norm_of_gram (X : Op ι) (t : ℝ) (ht : 0 ≤ t)
    (h : Xᴴ * X ≤ t^2 • (1 : Op ι)) : ‖X‖ ≤ t := by
  have e := CStarAlgebra.norm_le_iff_le_algebraMap (Xᴴ * X) (sq_nonneg t)
    (posSemidef_conjTranspose_mul_self X).nonneg
  rw [Matrix.l2_opNorm_conjTranspose_mul_self, ← pow_two, Algebra.algebraMap_eq_smul_one] at e
  exact le_of_sq_le_sq (e.mpr h) ht

theorem amp_mono (V : Matrix κ ι ℂ) {A B : Op ι} (h : A ≤ B) :
    V * A * Vᴴ ≤ V * B * Vᴴ := by
  rw [Matrix.le_iff] at *
  simpa only [Matrix.mul_sub, Matrix.sub_mul] using h.mul_mul_conjTranspose_same V

variable {τ : Type} [Fintype τ]

def pull (V : τ → Matrix κ ι ℂ) (X : Op κ) : Op ι := ∑ j, (V j)ᴴ * X * V j

def pushState (V : τ → Matrix κ ι ℂ) (A : Op ι) : Op κ := ∑ j, V j * A * (V j)ᴴ

theorem pull_dual (V : τ → Matrix κ ι ℂ) (A : Op ι) (X : Op κ) :
    trace (pushState V A * X) = trace (A * pull V X) := by
  simp only [pushState, pull, Matrix.sum_mul, Matrix.mul_sum, trace_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Matrix.mul_assoc]
  rw [trace_mul_comm (V j), Matrix.mul_assoc, Matrix.mul_assoc]

theorem pull_one (V : τ → Matrix κ ι ℂ) :
    pull V 1 = ∑ j, (V j)ᴴ * V j := by simp [pull]

theorem pull_mono (V : τ → Matrix κ ι ℂ) {X Y : Op κ} (h : X ≤ Y) :
    pull V X ≤ pull V Y :=
  Finset.sum_le_sum fun j _ => by simpa only [conjTranspose_conjTranspose] using amp_mono (V j)ᴴ h

theorem push_mono (V : τ → Matrix κ ι ℂ) {X Y : Op ι} (h : X ≤ Y) :
    pushState V X ≤ pushState V Y :=
  Finset.sum_le_sum fun j _ => amp_mono (V j) h

theorem pull_adj (V : τ → Matrix κ ι ℂ) (X : Op κ) :
    (pull V X)ᴴ = pull V Xᴴ := by
  simp only [pull, conjTranspose_sum, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]

theorem pull_smul (V : τ → Matrix κ ι ℂ) (r : ℝ) (X : Op κ) :
    pull V (r • X) = r • pull V X := by
  simp only [pull, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

theorem square_residual (V : τ → Matrix κ ι ℂ) (X : Op κ) (P : Op ι) :
    ∑ j, (X * V j - V j * P)ᴴ * (X * V j - V j * P) =
      pull V (Xᴴ * X) - (pull V X)ᴴ * P - Pᴴ * pull V X + Pᴴ * pull V 1 * P := by
  rw [pull_adj]
  simp only [pull, Matrix.sub_mul, Matrix.mul_sub, conjTranspose_sub, conjTranspose_mul,
    Matrix.sum_mul, Matrix.mul_sum, Matrix.mul_assoc, Matrix.mul_one, Finset.sum_sub_distrib]
  abel

theorem kadison (V : τ → Matrix κ ι ℂ) (hV : pull V 1 ≤ 1) (X : Op κ) :
    (pull V X)ᴴ * pull V X ≤ pull V (Xᴴ * X) := by
  let P := pull V X
  have ha : 0 ≤ ∑ j, (X * V j - V j * P)ᴴ * (X * V j - V j * P) :=
    Finset.sum_nonneg fun j _ => (posSemidef_conjTranspose_mul_self _).nonneg
  rw [square_residual] at ha
  have hb := amp_mono Pᴴ hV
  rw [conjTranspose_conjTranspose, mul_one] at hb
  have hc := add_nonneg ha (sub_nonneg.mpr hb)
  apply sub_nonneg.mp
  convert hc using 1
  dsimp [P]
  abel

theorem pull_norm (V : τ → Matrix κ ι ℂ) (hV : pull V 1 ≤ 1) (X : Op κ) :
    ‖pull V X‖ ≤ ‖X‖ := by
  apply norm_of_gram _ _ (norm_nonneg _)
  refine (kadison V hV X).trans ((pull_mono V (gram_bound X _ le_rfl)).trans ?_)
  rw [pull_smul]
  exact smul_le_smul_of_nonneg_left hV (sq_nonneg _)

theorem pull_herm (V : τ → Matrix κ ι ℂ) {X : Op κ} (h : X.IsHermitian) :
    (pull V X).IsHermitian := by rw [IsHermitian, pull_adj, h.eq]

theorem push_herm (V : τ → Matrix κ ι ℂ) {X : Op ι} (h : X.IsHermitian) :
    (pushState V X).IsHermitian := by
  simp only [IsHermitian, pushState, conjTranspose_sum, conjTranspose_mul,
    conjTranspose_conjTranspose, Matrix.mul_assoc, h.eq]

theorem pull_HC (V : τ → Matrix κ ι ℂ) (hV : pull V 1 ≤ 1) {X : Op κ} (hx : HC X) :
    HC (pull V X) := ⟨pull_herm V hx.1, (pull_norm V hV X).trans hx.2⟩

theorem rotate_mass (U : Matrix.unitaryGroup ι ℂ) (X : Op ι) : mass (rotate U X) = mass X := by
  rw [mass, rotate, Unitary.conjStarAlgAut_star_apply, trace_mul_comm _ (U : Op ι),
    ← Matrix.mul_assoc, show (U : Op ι) * star (U : Op ι) = 1 from U.property.2, one_mul]
  rfl

theorem rotate_norm (U : Matrix.unitaryGroup ι ℂ) (X : Op ι) : ‖rotate U X‖ = ‖X‖ := by
  rw [rotate, Unitary.conjStarAlgAut_star_apply, CStarRing.norm_mul_coe_unitary]
  exact CStarRing.norm_coe_unitary_mul (star U) X

def hermTraceNorm {A : Op ι} (h : A.IsHermitian) : ℝ := ∑ i, |h.eigenvalues i|

theorem hermTrace_le {A : Op ι} (h : A.IsHermitian) {X : Op ι} (hx : ‖X‖ ≤ 1) :
    |mass (A*X)| ≤ hermTraceNorm h := by
  let U := h.eigenvectorUnitary
  rw [← rotate_mass U, map_mul, rotate_diag h]
  simp only [mass, trace, Complex.re_sum, diag_apply, realDiag, diagonal_mul, Complex.re_ofReal_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul]
  have ht := (Complex.abs_re_le_norm (rotate U X i i)).trans (entry_le (rotate U X) i i)
  rw [rotate_norm] at ht
  exact mul_le_of_le_one_right (abs_nonneg _) (ht.trans hx)

theorem hermTrace_witness {A : Op ι} (h : A.IsHermitian) :
    ∃ X, HC X ∧ mass (A*X) = hermTraceNorm h := by
  let U := h.eigenvectorUnitary
  let s : ι → ℝ := fun i => if h.eigenvalues i < 0 then -1 else 1
  let X := (rotate U).symm (realDiag s)
  have e : rotate U X = realDiag s := (rotate U).apply_symm_apply _
  refine ⟨X, ⟨?_,?_⟩,?_⟩
  · change star X = X
    apply (rotate U).injective
    change rotate U (star X) = rotate U X
    rw [map_star,e]
    simp [realDiag, Matrix.star_eq_conjTranspose]
  · rw [← rotate_norm U X,e,realDiag,Matrix.l2_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    dsimp [s]
    split <;> simp
  · rw [← rotate_mass U, map_mul, rotate_diag h, e]
    simp only [mass, trace, Complex.re_sum, diag_apply, realDiag, diagonal_mul,
      Complex.re_ofReal_mul, diagonal_apply_eq, Complex.ofReal_re, hermTraceNorm]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [s]
    split
    · rw [mul_neg_one, abs_of_neg ‹_›]
    · rw [mul_one, abs_of_nonneg (le_of_not_gt ‹_›)]

theorem hermTrace_contract {τ : Type} [Fintype τ] (V : τ → Matrix κ ι ℂ)
    (hv : pull V 1 ≤ 1) {A : Op ι} (ha : A.IsHermitian) :
    hermTraceNorm (push_herm V ha) ≤ hermTraceNorm ha := by
  obtain ⟨X,hx,e⟩ := hermTrace_witness (push_herm V ha)
  rw [← e,mass,pull_dual]
  exact (le_abs_self _).trans (hermTrace_le ha (pull_HC V hv hx).2)


end Barrier.SquareTrace
