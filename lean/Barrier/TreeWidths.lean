import Barrier.TreeDepth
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

def standard (w : ℕ) := 240*w
def transverse (w : ℕ) (H : ℝ) := reach (standard w) w+(depth H+1)*w
def widthFactor (C : ℝ) := (800+depthFactor)*C

theorem widthFactor_pos (hC : 0 < C) : 0 < widthFactor C := by
  have := depthFactor_pos
  unfold widthFactor
  positivity

theorem transverse_le (hH : 0 < H) (hl : 1 ≤ Real.log H) (hw : 0 < w)
    (hw' : (w:ℝ) ≤ C*Real.log H) :
    ((transverse w H+2*w+1:ℕ):ℝ) ≤ widthFactor C*(Real.log H)^2 := by
  have hn : transverse w H+2*w+1 ≤ (800+(depth H+1))*w := by
    rw [transverse,reach,standard,add_mul 800]
    omega
  have hd : 800+((depth H+1:ℕ):ℝ) ≤ (800+depthFactor)*Real.log H := by
    linarith [depth_le hH hl]
  calc
    _ ≤ (((800+(depth H+1))*w:ℕ):ℝ) := Nat.cast_le.mpr hn
    _ = (800+((depth H+1:ℕ):ℝ))*(w:ℝ) := by push_cast; ring
    _ ≤ ((800+depthFactor)*Real.log H)*(C*Real.log H) := by gcongr; exact le_trans (by positivity) hd
    _ = _ := by unfold widthFactor; ring

theorem transverse_ge (w : ℕ) (H : ℝ) : standard w ≤ transverse w H := by
  unfold transverse reach
  omega

theorem trim_le (hw : 0 < w)
    (hw' : (w:ℝ) ≤ C*Real.log H) :
    ((trim (standard w) w+1+1:ℕ):ℝ) ≤ widthFactor C*Real.log H := by
  have h : trim (standard w) w+1+1 ≤ 800*w := by unfold trim reach standard; omega
  have h₁ : (800:ℝ) ≤ (800+depthFactor) := by linarith [depthFactor_pos]
  apply le_trans (Nat.cast_le (α := ℝ) |>.mpr h)
  rw [Nat.cast_mul,Nat.cast_ofNat,widthFactor,mul_assoc]
  exact mul_le_mul h₁ hw' (by positivity) (by linarith)

theorem short_le (hw : 0 < w) (hw' : (w:ℝ) ≤ C*Real.log H) :
    ((8*w+1:ℕ):ℝ) ≤ widthFactor C*Real.log H := by
  have h : 8*w+1 ≤ 800*w := by omega
  have h₁ : (800:ℝ) ≤ (800+depthFactor) := by linarith [depthFactor_pos]
  apply le_trans (Nat.cast_le (α := ℝ) |>.mpr h)
  rw [Nat.cast_mul,Nat.cast_ofNat,widthFactor,mul_assoc]
  exact mul_le_mul h₁ hw' (by positivity) (by linarith)

end PlanarScale

end Barrier.Thermal.Band


