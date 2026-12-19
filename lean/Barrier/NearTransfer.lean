import Barrier.NearProjection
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

open Example
variable {A₁ A₂ F D₁ : Alg d}

def transfer (P : Finset S) (H L : Alg d) (t : ℝ) :=
  averageOut P ((petz P H (t*Complex.I))ᴴ * L)

theorem transfer_eq (P : Finset S) (H L : Alg d) (t : ℝ) :
    transfer P H L t = mpow (averageOut P H) (t*Complex.I-1) *
      averageOut P (mpow H (1-t*Complex.I) * L) := by
  rw [transfer,petz_adj,Matrix.mul_assoc,average_left (power_support (avg_support P H) _)]

theorem transfer_fit (P : Finset S) (hh : H.PosDef) (L : Alg d) (t : ℝ) :
    averageOut P (H*(mpow H (-(t*Complex.I))*L)) =
    averageOut P H * (mpow (averageOut P H) (-(t*Complex.I)) * transfer P H L t) := by
  let S := averageOut P H
  have he : H * mpow H (-(t*Complex.I)) = mpow H (1-t*Complex.I) := by
    rw [sub_eq_add_neg,mpow_add,mpow_one hh]
  have ht : S * (mpow S (-(t*Complex.I)) * mpow S (t*Complex.I-1)) = 1 := by
    rw [← mpow_add,show -(t*Complex.I)+((t:ℂ)*Complex.I-1) = -1 by ring]
    exact (show mpow S 1 * mpow S (-1) = 1 by rw [← mpow_add,add_neg_cancel,mpow,flow_zero])
      |> fun h => by rwa [mpow_one (avg_positive P hh)] at h
  rw [← Matrix.mul_assoc H,he,transfer_eq,← Matrix.mul_assoc (mpow _ _),← Matrix.mul_assoc,ht,
    Matrix.one_mul]

theorem transfer_le (P : Finset S) (hh : H.PosDef) (L : Alg d) (t : ℝ) :
    sqr (averageOut P H) (transfer P H L t) ≤
    averageOut P (sqr H (mpow H (-(t*Complex.I))*L)) := by
  have hi := fit hh.posSemidef (support_prod (power_support (avg_support P H) _)
    (avg_support P _)) (transfer_fit P hh L t)
  rw [sqr_mul,regular (avg_positive P hh) (by simp)] at hi
  exact hi

theorem transfer_bound (P : Finset S) (h : State H) (hh : H.PosDef) (L : Alg d) (t : ℝ) :
    (trace (sqr (averageOut P H) (transfer P H L t))).re ≤ ‖L‖^2 := by
  have he := trace_order (transfer_le P hh L t)
  rw [avg_trace,sqr_mul,regular hh (by simp)] at he
  exact he.trans (sqr_trace h _)

end Barrier.Multi


