import Barrier.PlaneArea
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
open TwoD TwoD.B
namespace Barrier.Shell
open Schatten Propagation SquareTrace
set_option linter.unusedSectionVars false
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S} {h : Interaction d}
variable {μ : Micro} {L : ℕ} {periodic : Bool} {loc : S → Point μ L}
variable {R P X Y Q F : Finset S} {w u v : ℝ} {i j m : ℕ} {ρ σ : Alg d}

namespace Plane
open Thermal.Band.PlanarScale
variable {H C c p : ℝ} {W : ℕ} {U : Finset S}

def coeff (μ : Micro) := ((μ.dim:ℝ)^3 * Real.sqrt (area μ))^(1/16:ℝ)
def degree (μ : Micro) (c : ℝ) :=
  (Rate.power μ:ℝ) + (1+bill μ (c+1)*Real.log (treeFan 4 32))*(1/16)
def slope (μ : Micro) (c : ℝ) := treeRate (uniformBounds μ) (bill μ (c+1))/16

def testSum (p : ℝ) (T : Tests d) (K ρ : Alg d) (U : Finset S) :=
  testSquare p T U (target p K ρ) (boltz (1/p) K)

theorem testSum_nn (p : ℝ) (T : Tests d) (K ρ : Alg d) (U : Finset S) :
    0 ≤ testSum p T K ρ U :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem transform (hH : 0 < H) (μ : Micro) (c p : ℝ)
    (T : Tests d) (K ρ : Alg d) (U : Finset S) :
    H^(Rate.power μ) *
      (((μ.dim:ℝ)^3 * Real.sqrt (area μ)) *
        H ^ (1+bill μ (c+1)*Real.log (treeFan 4 32)) *
        Real.exp (treeRate (uniformBounds μ) (bill μ (c+1)) * (1/p) * (Real.log H)^4) *
        patchCost p T K U (target p K ρ))^(1/16:ℝ) =
      coeff μ * H^(degree μ c) * Real.exp (slope μ c * (1/p) * (Real.log H)^4) *
        testSum p T K ρ U ^ (1/32:ℝ) := by
  have ht : patchCost p T K U (target p K ρ) = Real.sqrt (testSum p T K ρ U) := rfl
  have ha := testSum_nn p T K ρ U
  rw [ht, Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity),
    Real.sqrt_eq_rpow (testSum p T K ρ U), ← Real.rpow_mul ha,
    ← Real.rpow_mul hH.le,← Real.exp_mul,coeff,degree,slope,
    Real.rpow_add hH,Real.rpow_natCast]
  rw [show (1/2:ℝ)*(1/16) = 1/32 by norm_num,
    show treeRate (uniformBounds μ) (bill μ (c+1)) * (1/p) * (Real.log H)^4 * (1/16) =
      treeRate (uniformBounds μ) (bill μ (c+1))/16 * (1/p) * (Real.log H)^4 by ring]
  ring

theorem estimate_distance (q : Valid μ W p H (c+1)) (hh : Physical μ L periodic loc h R)
    (he : Enclosure periodic loc R W H P U) (hρ : State ρ) (T : Tests d)
    (hm : p = 2*(m:ℝ)) :
    let K := μ.β • energy h
    H^(Rate.power μ) * Rate.distance periodic loc R P W m h ρ ^ (1/16:ℝ) ≤
      coeff μ * H^(degree μ c) * Real.exp (slope μ c * (1/p) * (Real.log H)^4) *
        testSum p T K ρ U ^ (1/32:ℝ) := by
  intro K
  rw [← transform q.positive]
  have hd := (q.patch_distance hh T hρ he).trans (min_le_right _ _)
  have := q.positive
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.rpow_le_rpow (Rate.distance_nn _ _ _ _ _ _ _ _) _ (by norm_num)
  simpa only [Rate.distance,zone,Nat.cast_ofNat,hm,K] using hd

end Plane

end Barrier.Shell


