import Barrier.WideReady
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
open TwoD TwoD.B
namespace Barrier.Wide
open Thermal Thermal.Band Propagation
open Planar Schatten Visible
set_option linter.unusedSectionVars false
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S} {h : Interaction d}
variable {μ : Micro} {L : ℕ} {periodic : Bool} {loc : S → Point μ L}
variable {R P U : Finset S} {i j : Fin μ.D} {a b : Point μ L} {x y : S} {M N : Finset S} {r s t u k g w m n l : ℕ} {p : ℝ}


open Shell Shell.Plane Thermal.Band.PlanarScale
variable {V : Set (Point μ L)} {c H : ℝ}

def rate (μ : Micro) (c : ℝ) := depthFactor+1+costRate μ c

theorem rate_pos (μ : Micro) (c : ℝ) : 0 < rate μ c := by
  have := depthFactor_pos
  have := costRate_nn μ c
  unfold rate
  positivity

theorem Conditions.width_pos (q : Conditions μ c H) : 1 ≤ (Plane.width c H:ℝ) :=
  μ.range_ge.trans q.scale.1

theorem Conditions.count (q : Conditions μ c H)
    (hh : Physical μ L periodic loc h R) (hv : PieceShape μ L (Plane.width c H) H V) :
    ((tests periodic loc R V (radius μ c H)).card:ℝ) ≤ H^(μ.D+1) := by
  apply (shape_budget hh hv q.large q.fits).1.trans
  rw [pow_succ']
  exact mul_le_mul_of_nonneg_right q.amount_le (pow_nonneg (zero_le_one.trans q.large) _)

theorem Conditions.depth (q : Conditions μ c H) :
    ((levels H+1:ℕ):ℝ) ≤ rate μ c * Real.log H := by
  have ht : (levels H:ℝ) ≤ depthFactor*Real.log H :=
    PlanarScale.depth_le (zero_lt_one.trans_le q.large) q.log
  have hu := mul_nonneg (costRate_nn μ c) (zero_le_one.trans q.log)
  rw [Nat.cast_add,Nat.cast_one,rate]
  linarith [q.log]

theorem Conditions.charge (q : Conditions μ c H) :
    (budget μ (side H) (wide μ c H):ℝ) ≤ rate μ c * growth μ H := by
  have h₁ := zero_lt_one.trans_le q.large
  have h₂ := zero_lt_one.trans_le q.log
  apply (budget_le μ q.pos q.large q.log q.width_pos).trans
  have := depthFactor_pos
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity))
    (by unfold growth; positivity)

theorem Conditions.span_pos (q : Conditions μ c H) : 0 < span μ c H := by
  have ht : 1 ≤ Plane.width c H := by exact_mod_cast q.width_pos
  exact ht.trans (Nat.le_add_right _ _)

end Barrier.Wide


