import Barrier.PlanarWindow
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
open TwoD TwoD.B
namespace Barrier.Thermal.Band
open Planar Schatten Visible
set_option linter.unusedSectionVars false
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S} {h : Interaction d}
variable {μ : Micro} {L : ℕ} {periodic : Bool} {loc : S → Point μ L}
variable {R P U : Finset S} {i : Bool} {a b x y : Fin L} {r s t u k g w : ℕ}

variable {p V : ℝ} {l n m j : ℕ} {J : Finset S}

namespace PlanarScale
open _root_.Barrier.Thermal.Band.Frame
variable {E : Bool → Bool → Fin L} {z : S} {H C : ℝ}

variable {ρ : Alg d}

def estimate (μ : Micro) (H C p : ℝ) (T : Tests d) (K ρ : Alg d) (J U : Finset S) : Prop :=
  let M := target p K ρ
  avoid p K J M ≤ min 1 (((μ.dim:ℝ)^3 * Real.sqrt (area μ)) *
    H ^ (1+bill μ C*Real.log (treeFan 4 32)) *
    Real.exp (treeRate (uniformBounds μ) (bill μ C) * (1/p) * (Real.log H)^4) *
    patchCost p T K U M)

theorem Valid.estimate_of_tree (q : Valid μ w p H C)
    (hh : Physical μ L periodic loc h R) (T : Tests d) (hρ : State ρ)
    (tree : PartitionTree U 4 p (μ.β • energy h) 32 J j l)
    (hi : U ⊆ R) (hv : (U.card:ℝ) ≤ area μ*H^2)
    (hd : j ≤ depth H+1)
    (hl : l ≤ Band.Frame.branch μ (standard w) (transverse w H) w (depth H)) :
    estimate μ H C p T (μ.β • energy h) ρ J U := by
  have h₁ := (Nat.cast_le.mpr hd).trans (depth_bound μ C q.positive q.log)
  have h₂ := (Nat.cast_le.mpr hl).trans (branch_bound μ q.positive q.log q.parameters.width q.upper)
  exact tree.planar_bound q.parameters.power hh q.parameters.halfTime q.exchange (by norm_num)
    hi T hρ q.positive h₁ h₂ (sqrt_bound q.positive hv)

theorem Valid.frame_distance (q : Valid μ w p H C)
    (hh : Physical μ L periodic loc h R) (T : Tests d) (hρ : State ρ)
    (ho : ordered E) (he : sizes E n) (hn : (n:ℝ) ≤ 4*H)
    (hJ : J ⊆ frame periodic loc R E (standard w) (standard w)) :
    estimate μ H C p T (μ.β • energy h) ρ J
      (frame periodic loc R E (standard w) (transverse w H)) := by
  have tr := Band.Frame.tree q.parameters hh he
    (le_refl (transverse w H)) (depth_ok q.positive hn) (Finset.Subset.refl _)
    (size_bound μ hn q.fits) hJ
  exact q.estimate_of_tree hh T hρ tr (fun _ hz => (mem_frame.mp hz).1)
    (frame_area q.parameters.plane hh ho he (transverse_ge _ _) hn q.fits) le_rfl le_rfl

end PlanarScale

end Barrier.Thermal.Band


