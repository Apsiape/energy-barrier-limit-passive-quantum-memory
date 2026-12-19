import Barrier.ResolutionTests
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

def front (μ : Micro) := ((μ.dim:ℝ)^3)^(1/16:ℝ)
def degree (μ : Micro) (C c : ℝ) := (Rate.power μ:ℝ) + fan μ C c * (1/16)

theorem transform (hH : 0 < H) (μ : Micro) (C c p : ℝ) (x : ℝ) (hx : 0 ≤ x) :
    H^(Rate.power μ) *
      ((μ.dim:ℝ)^3 * H ^ (fan μ C c) *
        Real.exp (slope μ C c * (1/p) * Wide.growth μ H) * Real.sqrt x)^(1/16:ℝ) =
      front μ * H^(degree μ C c) * Real.exp (slope μ C c / 16 * (1/p) * Wide.growth μ H) *
        x ^ (1/32:ℝ) := by
  rw [Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity),
    Real.sqrt_eq_rpow x, ← Real.rpow_mul hx,
    ← Real.rpow_mul hH.le,← Real.exp_mul,front,degree,
    Real.rpow_add hH,Real.rpow_natCast]
  rw [show (1/2:ℝ)*(1/16) = 1/32 by norm_num,
    show slope μ C c * (1/p) * Wide.growth μ H * (1/16) =
      slope μ C c / 16 * (1/p) * Wide.growth μ H by ring]
  ring

theorem Valid.estimate (q : Valid μ C c H)
    (hh : Physical μ L periodic loc h R) (hv : PieceShape μ L (Plane.width c H) H V)
    (T : Tests d) {ρ : Alg d} (hρ : State ρ) :
    let p := Plane.exponent μ C c H
    let U := tests periodic loc R V (outer μ C c H)
    let P := occupied loc R V
    let w := Plane.width c H
    H^(Rate.power μ) * Rate.distance periodic loc R P w (multiple μ C w) h ρ ^ (1/16:ℝ) ≤
      front μ * H^(degree μ C c) * Real.exp (slope μ C c / 16 * (1/p) * Wide.growth μ H) *
        testSum p T (μ.β • energy h) ρ U ^ (1/32:ℝ) := by
  intro p U P w
  have hp := zero_lt_one.trans_le q.data.positive
  rw [← transform hp _ _ _ _ _ (testSum_nn _ _ _ _ _)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.rpow_le_rpow (Rate.distance_nn _ _ _ _ _ _ _ _) _ (by norm_num)
  apply (q.patch hh hv T hρ).trans
  exact mul_le_mul_of_nonneg_left (q.patch_test T _ _ V periodic loc R _) (by positivity)

end Barrier.Resolution


