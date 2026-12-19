import Barrier.MultiUniform
noncomputable section
open Matrix TwoD TwoD.B Set MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier.Multi
open SquareTrace Schatten
set_option linter.unusedSectionVars false
variable {A B D : Type} [Fintype A] [Fintype B] [Fintype D]
  [DecidableEq A] [DecidableEq B] [DecidableEq D]
variable {ρ σ τ X Y T U V : Op A} {a b c u v s t p q r : ℝ}
variable {f g : ℝ → Op A}

open Block Propagation
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
variable {H η ξ : Alg d} {B₀ : Block.Circuit d} {m T₀ : ℝ}

open Thermal Thermal.Visible
open scoped ComplexConjugate
variable {I : Type} [Fintype I] {P Q R : Finset S} {z : ℂ}
variable {J K : I → Alg d} {W G L M N : Alg d}

def row (V : I → Op A) : Matrix A (I × A) ℂ :=
  Matrix.of fun a b => V b.1 a b.2

theorem row_mul (V W : I → Op A) : row V * (row W)ᴴ = ∑ i, V i * (W i)ᴴ := by
  ext a b
  simp only [row,Matrix.mul_apply,conjTranspose_apply,of_apply,Fintype.sum_prod_type,
    Matrix.sum_apply]

def rowSq (V : I → Op A) := ∑ i, V i * (V i)ᴴ

theorem row_gram (V : I → Op A) : row V * (row V)ᴴ = rowSq V := row_mul _ _

theorem row_factor [Nonempty A] (V : I → Op A) :
    ∃ U : Matrix A (I × A) ℂ, ‖U‖ ≤ 1 ∧ CFC.sqrt (rowSq V) * U = row V := by
  let T := rowSq V
  have ht : 0 ≤ T := (posSemidef_self_mul_conjTranspose (row V)).nonneg.trans_eq (row_gram V)
  have he : CFC.sqrt T * (CFC.sqrt T)ᴴ = row V * (row V)ᴴ := by
    rw [row_gram,sqrt_adj,CFC.sqrt_mul_sqrt_self _ ht]
  obtain ⟨U,D,hu,he',_⟩ := gram_split he
  refine ⟨U,?_,he'⟩
  have hh : U * Uᴴ ≤ 1 :=
    (le_add_of_nonneg_right (posSemidef_self_mul_conjTranspose D).nonneg).trans_eq hu
  have hn := CStarAlgebra.norm_le_norm_of_le_of_nonneg hh
    (posSemidef_self_mul_conjTranspose U).nonneg
  have hm := Matrix.l2_opNorm_conjTranspose_mul_self Uᴴ
  rw [conjTranspose_conjTranspose, Matrix.l2_opNorm_conjTranspose] at hm
  rw [hm,norm_one] at hn
  nlinarith

end Barrier.Multi


