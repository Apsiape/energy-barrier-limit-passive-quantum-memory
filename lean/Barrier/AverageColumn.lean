import Barrier.AverageStack
/- Adapted from the LaneB recovery proofs of the square-tori formalization, DOI 10.5281/zenodo.25365332. -/
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
open TwoD TwoD.B
namespace Barrier.Thermal
open LightCone
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

open Propagation
variable {h : Interaction d} {P U R : Finset S}
variable {b : Bounds} {r a t q j : ℝ}
variable {μ : Micro} {L : ℕ} {periodic : Bool} {loc : S → Point μ L}


open Schatten
variable {Z : ℕ → Finset S} {X : Alg d}


variable {m : ℕ} {ν : Measure ℝ} {f : ℝ → Alg d} {g : ℝ → ℝ}
variable {k : ℝ → ℂ} {H : Alg d}

variable {y v : ℝ} {h' : Interaction d}

open SquareTrace
variable {K D E Y : Alg d} {G G' : ℝ → Alg d} {Q : Finset S}

namespace Visible
variable {α : Type} [Fintype α] {B : Layout}

theorem column_one (X : Alg d) (h : averageOut P (Xᴴ * X) = 1) : column P X ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  rw [column_sq,h,one_pow]
  exact unitary_bound (Submonoid.one_mem _)

theorem column_right (X : Alg d) (hs : Supported d Pᶜ Y) :
    column P (X * Y) ≤ column P X * ‖Y‖ := by
  apply le_of_sq_le_sq _ (mul_nonneg (column_nonneg _ _) (norm_nonneg _))
  rw [column_sq,mul_pow,column_sq,conjTranspose_mul,mul_assoc,← mul_assoc Xᴴ,
    average_left (support_adj hs),average_right hs]
  apply (norm_mul_le _ _).trans
  rw [Matrix.l2_opNorm_conjTranspose]
  exact (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _)).trans_eq (by ring)

theorem column_left (A X : Alg d) : column P (A * X) ≤ ‖A‖ * column P X := by
  apply le_of_sq_le_sq _ (mul_nonneg (norm_nonneg A) (column_nonneg _ _))
  rw [column_sq,mul_pow,column_sq]
  have he := avg_mono P (amp_mono Xᴴ (gram_bound A ‖A‖ le_rfl))
  rw [conjTranspose_conjTranspose,Matrix.mul_smul,mul_one,Matrix.smul_mul,avg_smul,
    ← mul_assoc,mul_assoc (Xᴴ * Aᴴ),← conjTranspose_mul] at he
  have hz : (0 : Alg d) ≤ averageOut P ((A * X)ᴴ * (A * X)) := by
    have he' := avg_mono P (Matrix.posSemidef_conjTranspose_mul_self (A*X)).nonneg
    rwa [← avg_apply,map_zero] at he'
  apply (CStarAlgebra.norm_le_norm_of_le_of_nonneg he hz).trans_eq
  rw [norm_smul,Real.norm_of_nonneg (sq_nonneg _)]

theorem column_add (X Y : Alg d) : column P (X+Y) ≤ column P X + column P Y := by
  obtain ⟨α,_,F,_,he⟩ := column_stack (d := d) P
  rw [he,map_add,he,he]
  exact norm_add_le _ _

theorem gram_delta (X Y : Alg d) :
    ‖averageOut P (Xᴴ*X) - averageOut P (Yᴴ*Y)‖ ≤
      (column P X + column P Y) * column P (X-Y) := by
  obtain ⟨α,_,F,hg,he⟩ := column_stack (d := d) P
  rw [← hg,← hg,he,he,he]
  have he : (F X)ᴴ * F X - (F Y)ᴴ * F Y =
      (F X)ᴴ * F (X-Y) + (F (X-Y))ᴴ * F Y := by
    rw [map_sub,conjTranspose_sub,Matrix.mul_sub,Matrix.sub_mul]
    abel
  rw [he,add_mul,mul_comm ‖F Y‖]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · simpa only [Matrix.l2_opNorm_conjTranspose] using
      Matrix.l2_opNorm_mul (F X)ᴴ (F (X-Y))
  · simpa only [Matrix.l2_opNorm_conjTranspose] using
      Matrix.l2_opNorm_mul (F (X-Y))ᴴ (F Y)


end Visible
end Barrier.Thermal


