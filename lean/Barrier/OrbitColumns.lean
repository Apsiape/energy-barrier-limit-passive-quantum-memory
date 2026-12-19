import Barrier.CompareColumns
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

variable {A W J T V : Alg d}

def revolve (A X : Alg d) := A * X * Aᴴ

theorem column_triangle (X Y W : Alg d) :
    column P (X-W) ≤ column P (X-Y) + column P (Y-W) := by
  obtain ⟨α,_,F,_,he⟩ := column_stack (d := d) P
  simp only [he,map_sub]
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _

theorem column_symm (X Y : Alg d) : column P (X-Y) = column P (Y-X) := by
  obtain ⟨α,_,F,_,he⟩ := column_stack (d := d) P
  simp only [he,map_sub,norm_sub_rev (F X)]

theorem revolve_contraction (hq : A ∈ unitary (Alg d)) (ha : Supported d Pᶜ A) (X : Alg d) :
    column P (revolve A X) ≤ column P X := by
  apply (column_right _ (support_adj ha)).trans
  apply (mul_le_of_le_one_right (column_nonneg _ _) (unitary_bound (unitary_star hq))).trans
  exact (column_left _ _).trans (mul_le_of_le_one_left (column_nonneg _ _) (unitary_bound hq))

theorem revolve_continuity (hq : A ∈ unitary (Alg d)) (ha : Supported d Pᶜ A) (X Y : Alg d) :
    column P (revolve A X - revolve A Y) ≤ column P (X-Y) := by
  have h := revolve_contraction hq ha (X-Y)
  rwa [revolve,mul_sub,sub_mul] at h

theorem revolve_fixed (hq : A ∈ unitary (Alg d)) (hc : Commute A X) : revolve A X = X := by
  rw [revolve,hc.eq,mul_assoc,show A * Aᴴ = 1 from hq.2,mul_one]

theorem revolve_close (hq : A ∈ unitary (Alg d)) (hu : J ∈ unitary (Alg d))
    (ha : Supported d Pᶜ A) (hj : Supported d Pᶜ J)
    (hx : column P X ≤ 1) (hc : Commute J Y) :
    column P (revolve A X - X) ≤ 2 * ‖A-J‖ + 2 * column P (X-Y) := by
  apply (column_triangle _ (revolve J X) _).trans
  rw [two_mul,two_mul]
  apply add_le_add
  · exact column_compare hu hq ha hj hx
  · apply (column_triangle _ (revolve J Y) _).trans
    apply add_le_add (revolve_continuity hu hj X Y)
    rw [revolve_fixed hu hc,column_symm]

end Visible
end Barrier.Thermal


