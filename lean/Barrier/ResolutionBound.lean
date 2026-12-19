import Barrier.ResolutionReady
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
open TwoD TwoD.B
namespace Barrier.Resolution
open Shell Shell.Plane Nested.Growth Wide Broad
open Thermal Thermal.Band Propagation
open Planar Schatten Visible
set_option linter.unusedSectionVars false
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S} {h : Interaction d}
variable {μ : Micro} {L : ℕ} {periodic : Bool} {loc : S → Point μ L}
variable {R P U : Finset S} {i j : Fin μ.D} {a b : Point μ L} {x y : S} {M N : Finset S} {r s t u k g w m n l : ℕ} {p : ℝ}


open Thermal.Band.PlanarScale
variable {V : Set (Point μ L)} {c C H : ℝ}
def rate (μ : Micro) (C c : ℝ) := depthFactor+1+costRate μ C c

theorem rate_pos (μ : Micro) (C c : ℝ) : 0 < rate μ C c := by
  have := depthFactor_pos
  have := costRate_nn μ C c
  unfold rate
  positivity

theorem Valid.width_pos (q : Valid μ C c H) : 1 ≤ (Plane.width c H:ℝ) :=
  μ.range_ge.trans q.scale.1

theorem Valid.count (q : Valid μ C c H)
    (hh : Physical μ L periodic loc h R) (hv : PieceShape μ L (Plane.width c H) H V) :
    ((tests periodic loc R V (radius μ C c H)).card:ℝ) ≤ H^(μ.D+1) := by
  apply (shape_budget hh hv q.data.positive q.fits).1.trans
  rw [pow_succ']
  exact mul_le_mul_of_nonneg_right q.amount_le (pow_nonneg (zero_le_one.trans q.data.positive) _)

theorem Valid.depth (q : Valid μ C c H) :
    ((Wide.levels H+1:ℕ):ℝ) ≤ rate μ C c * Real.log H := by
  have ht : (Wide.levels H:ℝ) ≤ depthFactor*Real.log H :=
    PlanarScale.depth_le (zero_lt_one.trans_le q.data.positive) q.data.log
  have hu := mul_nonneg (costRate_nn μ C c) (zero_le_one.trans q.data.log)
  rw [Nat.cast_add,Nat.cast_one,rate]
  linarith [q.data.log]

theorem Valid.charge (q : Valid μ C c H) :
    (budget μ (side H) (wide μ C c H):ℝ) ≤ rate μ C c * Wide.growth μ H := by
  have h₁ := zero_lt_one.trans_le q.data.positive
  have h₂ := zero_lt_one.trans_le q.data.log
  apply (budget_le q.coefficient q.pos q.data.positive q.data.log q.width_pos).trans
  have := depthFactor_pos
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity))
    (by unfold Wide.growth; positivity)

theorem Valid.span_pos (q : Valid μ C c H) : 0 < span μ C c H := by
  have ht : 1 ≤ Plane.width c H := by exact_mod_cast q.width_pos
  exact ht.trans (span_ge μ q.data.power q.data.log _)

end Barrier.Resolution


