import FiniteLean.QIT.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.Matrix.Order

/-!
# Partial traces

For finite types `X, Y`, on `Matrix (X × Y) (X × Y) ℂ`:
* `ptrR M x x' = ∑ y, M (x, y) (x', y)` traces out the second factor;
* `ptrL M y y' = ∑ x, M (x, y) (x, y')` traces out the first factor (`ptrL M = ptrR (swap M)`).

Basic facts: linearity, trace preservation, `ptrR (A ⊗ₖ B) = Tr B • A`, `ptrL (A ⊗ₖ B) = Tr A • B`,
positivity preservation (`ptrR M = ∑_y Vyᴴ M Vy`), and the duality
`Tr (M (A ⊗ₖ 1)) = Tr (ptrR M · A)`, `Tr (M (1 ⊗ₖ B)) = Tr (ptrL M · B)`.
-/

set_option linter.unusedSectionVars false

namespace QIT

open Matrix
open scoped ComplexOrder Kronecker

variable {X Y : Type} [Fintype X] [Fintype Y]

/-- Partial trace over the second factor. -/
def ptrR (M : Matrix (X × Y) (X × Y) ℂ) : Matrix X X ℂ := Matrix.of fun x x' => ∑ y, M (x, y) (x', y)

/-- Partial trace over the first factor. -/
def ptrL (M : Matrix (X × Y) (X × Y) ℂ) : Matrix Y Y ℂ := Matrix.of fun y y' => ∑ x, M (x, y) (x, y')

theorem ptrL_eq (M : Matrix (X × Y) (X × Y) ℂ) :
    ptrL M = ptrR (M.submatrix (Equiv.prodComm Y X) (Equiv.prodComm Y X)) := rfl

theorem ptrR_apply (M : Matrix (X × Y) (X × Y) ℂ) (x x' : X) :
    ptrR M x x' = ∑ y, M (x, y) (x', y) := rfl

theorem ptrR_add (M N : Matrix (X × Y) (X × Y) ℂ) : ptrR (M + N) = ptrR M + ptrR N := by
  ext x x'; simp [ptrR, Finset.sum_add_distrib]

theorem ptrR_smul (c : ℂ) (M : Matrix (X × Y) (X × Y) ℂ) : ptrR (c • M) = c • ptrR M := by
  ext x x'; simp [ptrR, Finset.mul_sum]

theorem ptrR_rsmul (c : ℝ) (M : Matrix (X × Y) (X × Y) ℂ) : ptrR (c • M) = c • ptrR M := by
  ext x x'; simp [ptrR, Finset.mul_sum, Complex.real_smul]

theorem ptrL_add (M N : Matrix (X × Y) (X × Y) ℂ) : ptrL (M + N) = ptrL M + ptrL N := by
  ext y y'; simp [ptrL, Finset.sum_add_distrib]

theorem ptrL_rsmul (c : ℝ) (M : Matrix (X × Y) (X × Y) ℂ) : ptrL (c • M) = c • ptrL M := by
  ext y y'; simp [ptrL, Finset.mul_sum, Complex.real_smul]

theorem trace_ptrR (M : Matrix (X × Y) (X × Y) ℂ) : (ptrR M).trace = M.trace := by
  simp [ptrR, trace, Fintype.sum_prod_type]

theorem trace_ptrL (M : Matrix (X × Y) (X × Y) ℂ) : (ptrL M).trace = M.trace := by
  rw [ptrL_eq, trace_ptrR]
  simp only [trace, diag, submatrix_apply]
  exact Fintype.sum_equiv (Equiv.prodComm Y X) _ _ (fun _ => rfl)

theorem ptrR_kronecker (A : Matrix X X ℂ) (B : Matrix Y Y ℂ) : ptrR (A ⊗ₖ B) = B.trace • A := by
  ext x x'
  simp [ptrR, trace, Finset.mul_sum, mul_comm]

theorem ptrL_kronecker (A : Matrix X X ℂ) (B : Matrix Y Y ℂ) : ptrL (A ⊗ₖ B) = A.trace • B := by
  ext y y'
  simp [ptrL, trace, Finset.sum_mul]

theorem ptrR_conjTranspose (M : Matrix (X × Y) (X × Y) ℂ) : ptrR Mᴴ = (ptrR M)ᴴ := by
  ext x x'; simp [ptrR]

theorem ptrL_conjTranspose (M : Matrix (X × Y) (X × Y) ℂ) : ptrL Mᴴ = (ptrL M)ᴴ := by
  ext y y'; simp [ptrL]

variable [DecidableEq X] [DecidableEq Y]

/-- The isometry `x ↦ (x, y)`. -/
def embR (y : Y) : Matrix (X × Y) X ℂ := Matrix.of fun p x => if p = (x, y) then 1 else 0

theorem ptrR_eq_sum (M : Matrix (X × Y) (X × Y) ℂ) :
    ptrR M = ∑ y, (embR y)ᴴ * M * embR y := by
  ext x x'
  simp only [ptrR, of_apply, Matrix.sum_apply, mul_apply, embR, conjTranspose_apply]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp [ite_mul, mul_ite, Fintype.sum_prod_type, Prod.ext_iff, eq_comm,
    apply_ite (star : ℂ → ℂ), ite_and]

theorem embR_injective (y : Y) : Function.Injective (embR (X := X) y).mulVec := by
  intro v w h
  funext x
  have := congrFun h (x, y)
  simpa [embR, mulVec, dotProduct, Fintype.sum_prod_type, Prod.ext_iff, eq_comm] using this

theorem ptrR_posSemidef {M : Matrix (X × Y) (X × Y) ℂ} (hM : M.PosSemidef) : (ptrR M).PosSemidef := by
  rw [ptrR_eq_sum]
  exact posSemidef_sum _ fun y _ => hM.conjTranspose_mul_mul_same _

theorem ptrR_posDef [Nonempty Y] {M : Matrix (X × Y) (X × Y) ℂ} (hM : M.PosDef) : (ptrR M).PosDef := by
  classical
  obtain ⟨y0⟩ := ‹Nonempty Y›
  rw [ptrR_eq_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ y0)]
  exact (hM.conjTranspose_mul_mul_same (embR_injective y0)).add_posSemidef
    (posSemidef_sum _ fun y _ => hM.posSemidef.conjTranspose_mul_mul_same _)

theorem posDef_submatrix_equiv' {n m : Type} [Fintype n] [Fintype m] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : M.PosDef) (e : m ≃ n) : (M.submatrix e e).PosDef :=
  hM.submatrix e.injective

theorem ptrL_posDef [Nonempty X] {M : Matrix (X × Y) (X × Y) ℂ} (hM : M.PosDef) : (ptrL M).PosDef := by
  rw [ptrL_eq]
  exact ptrR_posDef (posDef_submatrix_equiv' hM _)

/-- Duality: `Tr (M (A ⊗ 1)) = Tr (Tr_Y M · A)`. -/
theorem trace_mul_kronecker_one (M : Matrix (X × Y) (X × Y) ℂ) (A : Matrix X X ℂ) :
    (M * (A ⊗ₖ (1 : Matrix Y Y ℂ))).trace = (ptrR M * A).trace := by
  simp only [trace, diag, mul_apply, kronecker_apply, one_apply, ptrR, of_apply,
    Fintype.sum_prod_type, mul_ite, mul_zero, mul_one, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Finset.sum_mul]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_comm

/-- Duality: `Tr (M (1 ⊗ B)) = Tr (Tr_X M · B)`. -/
theorem trace_mul_one_kronecker (M : Matrix (X × Y) (X × Y) ℂ) (B : Matrix Y Y ℂ) :
    (M * ((1 : Matrix X X ℂ) ⊗ₖ B)).trace = (ptrL M * B).trace := by
  simp only [trace, diag, mul_apply, kronecker_apply, one_apply, ptrL, of_apply,
    Fintype.sum_prod_type, ite_mul, mul_ite, zero_mul, mul_zero, one_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  exact Finset.sum_comm

theorem ptrR_one : ptrR (1 : Matrix (X × Y) (X × Y) ℂ) = (Fintype.card Y : ℂ) • 1 := by
  rw [← one_kronecker_one, ptrR_kronecker, trace_one]

theorem ptrL_one : ptrL (1 : Matrix (X × Y) (X × Y) ℂ) = (Fintype.card X : ℂ) • 1 := by
  rw [← one_kronecker_one, ptrL_kronecker, trace_one]
end QIT
