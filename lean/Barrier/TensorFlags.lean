import Barrier.SampleTail

noncomputable section
open Matrix TwoD Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]

open Filter Topology SquareTrace
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def branches (p : I → ℝ) (v : I → A → ℂ) : Matrix A I ℂ :=
  Matrix.of fun a i => (Real.sqrt (p i) : ℂ) * v i a

theorem branch_scale {p : I → ℝ} (hp : ∀ i, 0 ≤ p i) (v : I → A → ℂ) (i : I) :
    columnState (branches p v) i = p i • vecMulVec (v i) (star (v i)) := by
  ext a b
  simp only [columnState,branches,of_apply,vecMulVec_apply,Pi.star_apply,star_mul,
    Matrix.smul_apply,Complex.real_smul,Complex.star_def,Complex.conj_ofReal]
  have hr : (Real.sqrt (p i) : ℂ)^2 = p i := by exact_mod_cast Real.sq_sqrt (hp i)
  linear_combination v i a * (starRingEnd ℂ) (v i b) * hr

def powerFlags (V : Matrix (A × B) I ℂ) (n : ℕ) :
    Matrix (Registers A B n) (Fin n → I) ℂ := Matrix.of fun x y =>
  ∏ k, V (x.1 k,x.2 k) (y k)

theorem powerFlags_gram (V : Matrix (A × B) I ℂ) (n : ℕ) :
    powerFlags V n * (powerFlags V n)ᴴ = copies (V * Vᴴ) n := by
  ext x y
  simp only [powerFlags,Matrix.mul_apply,conjTranspose_apply,of_apply,copies,star_prod,
    ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun k a => V (x.1 k,x.2 k) a * star (V (y.1 k,y.2 k) a))).symm

theorem powerFlags_left (V : Matrix (A × B) I ℂ) {n : ℕ} (x : Fin n → I) :
    dropR (columnState (powerFlags V n) x) =
      tensorWord (fun k => dropR (columnState V (x k))) := by
  ext a b
  simp only [powerFlags,dropR,columnState,tensorWord,of_apply,vecMulVec_apply,Pi.star_apply,
    star_prod,← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun k c => V (a k,c) (x k) * star (V (b k,c) (x k)))).symm

theorem tensorWord_scale {n : ℕ} (p : Fin n → ℝ) (X : Fin n → Op A) :
    tensorWord (fun k => p k • X k) = (∏ k, p k) • tensorWord X := by
  ext x y
  simp [tensorWord,Complex.real_smul,Finset.prod_mul_distrib]

theorem word_effect {ρ : I → Op A} (h : ∀ i, State (ρ i)) (n : ℕ) (x : Fin n → I)
    {r : ℝ} (hr : 0 ≤ r) :
    let w := fun i => (h i).1.isHermitian.eigenvalues
    ∃ T : Op (Fin n → A), (0 ≤ T ∧ T ≤ 1 ∧ mass T ≤ r) ∧
      mass (tensorWord (fun k => ρ (x k)) * (1 - T)) =
        ∑ y : Fin n → A, if r * (∏ k, w (x k) (y k)) < 1 then (∏ k, w (x k) (y k)) else 0 := by
  intro w
  apply threshold_effect
    (tensorUnitary (fun k => (h (x k)).1.isHermitian.eigenvectorUnitary))
    (fun y => ∏ k, w (x k) (y k)) _ _ _ hr
  · rw [rotate_word]
    simp only [rotate_diag (h _).1.isHermitian]
    exact tensorWord_diag _
  · exact fun y => Finset.prod_nonneg fun k _ => (h _).1.eigenvalues_nonneg _
  · have ht (k) : ∑ a, w (x k) a = 1 :=
      Houghton.sum_eig_of_trace (h _).1.isHermitian (h _).2
    rw [← Fintype.prod_sum (fun k => w (x k))]
    simp [ht]

end Barrier


