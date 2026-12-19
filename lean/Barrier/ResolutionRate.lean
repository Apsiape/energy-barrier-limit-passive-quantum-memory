import Barrier.ResolutionLog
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
def costRate (μ : Micro) (C c : ℝ) :=
  ((μ.D:ℝ)^2+48) * (8*(coeff μ C c+1))^2 * 36^(μ.D-2) * μ.occupancy

theorem costRate_nn (μ : Micro) (C c : ℝ) : 0 ≤ costRate μ C c := by unfold costRate; positivity

theorem budget_le (hC : threshold μ ≤ C) (hc : 0 < c) (hH : 1 ≤ H) (hl : 1 ≤ Real.log H)
    (hw : 1 ≤ (Plane.width c H:ℝ)) :
    (budget μ (side H) (wide μ C c H):ℝ) ≤ costRate μ C c * Wide.growth μ H := by
  have h₁ := zero_lt_one.trans_le hH
  have h₂ := zero_lt_one.trans_le hl
  have hu : (wide μ C c H:ℝ)+1 ≤ (coeff μ C c+1)*(Real.log H)^(μ.D+3) := by
    rw [add_one_mul]
    exact add_le_add (wide_le hC hc h₁ hl hw) (one_le_pow₀ hl)
  have hs : 4*((side H:ℝ)+1) ≤ 36*H := by
    unfold Wide.side
    push_cast
    linarith [Nat.floor_le (show 0 ≤ 4*H by positivity)]
  unfold budget Wide.charge loadPair
  push_cast
  rw [← sq]
  calc
    _ ≤ ((μ.D:ℝ)^2+48) * ((8*((coeff μ C c+1)*(Real.log H)^(μ.D+3)))^2 *
        (36*H)^(μ.D-2) * μ.occupancy) := by gcongr
    _ = _ := by
      rw [costRate,Wide.growth,show 2*μ.D+6=(μ.D+3)*2 by omega,pow_mul,mul_pow,mul_pow,mul_pow]
      ring

end Barrier.Resolution


