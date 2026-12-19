import Barrier.FarRows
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

theorem row_holder [Nonempty A] (hpq : p.HolderConjugate q) (hp : 1 < p) {C : I → Op A} (D : I → Op A)
    (hC : rowSq C = 1) (hX : sn q X ≤ 1) :
    ‖trace ((∑ i, C i * (D i)ᴴ) * X)‖ ≤ sn p (CFC.sqrt (rowSq D)) := by
  obtain ⟨U,hu,hd⟩ := row_factor D
  have hm := Matrix.l2_opNorm_conjTranspose_mul_self (row C)ᴴ
  rw [conjTranspose_conjTranspose,Matrix.l2_opNorm_conjTranspose,row_gram,hC,norm_one] at hm
  have hC' : ‖row C‖ ≤ 1 := by nlinarith
  have hb : ‖row C * Uᴴ‖ ≤ 1 := by
    apply (Matrix.l2_opNorm_mul _ _).trans
    rw [Matrix.l2_opNorm_conjTranspose]
    exact (mul_le_of_le_one_right (norm_nonneg _) hu).trans hC'
  apply (trace_holder hpq _ _).trans
  apply (mul_le_of_le_one_right (Schatten.nonneg _ _) hX).trans
  rw [← row_mul,← hd,conjTranspose_mul,sqrt_adj,← Matrix.mul_assoc]
  exact (sn_mul_left hp _ _).trans (mul_le_of_le_one_left (Schatten.nonneg _ _) hb)

theorem row_push (V : I → Op A) : rowSq V = pushState V 1 := by simp [pushState,rowSq]

theorem trace_ext (h : ∀ Z : Op A, trace (X * Z) = trace (Y * Z)) : X = Y := by
  apply sub_eq_zero.mp
  apply trace_mul_conjTranspose_self_eq_zero_iff.mp
  rw [Matrix.sub_mul,trace_sub,h,sub_self]

end Barrier.Multi


