import Barrier.TreeVolumes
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

def bill (μ : Micro) (C : ℝ) :=
  depthFactor+(64+48*depthFactor)*(widthFactor C)^2*μ.occupancy

theorem depth_bill (μ : Micro) (C : ℝ) : depthFactor ≤ bill μ C := by
  have := depthFactor_pos
  unfold bill
  exact le_add_of_nonneg_right (by positivity)

theorem depth_bound (μ : Micro) (C : ℝ) (hH : 0 < H) (hl : 1 ≤ Real.log H) :
    ((depth H+1:ℕ):ℝ) ≤ bill μ C*Real.log H :=
  (depth_le hH hl).trans (mul_le_mul_of_nonneg_right (depth_bill μ C) (zero_le_one.trans hl))

theorem branch_bound (μ : Micro) (hH : 0 < H) (hl : 1 ≤ Real.log H) (hw : 0 < w)
    (hw' : (w:ℝ) ≤ C*Real.log H) :
    (Band.Frame.branch μ (standard w) (transverse w H) w (depth H):ℝ) ≤ bill μ C*(Real.log H)^4 := by
  have ht := trim_le hw hw'
  have hu := transverse_le hH hl hw hw'
  have hs := short_le hw hw'
  have hu' : ((transverse w H+1:ℕ):ℝ) ≤ widthFactor C*(Real.log H)^2 :=
    (Nat.cast_le.mpr (by omega : transverse w H+1 ≤ transverse w H+2*w+1)).trans hu
  have h₁ := volume_le μ ht ht
  have h₂ := volume_le μ hu' hs
  have hd := depth_le hH hl
  have h₃ := depthFactor_pos
  have h₄ := zero_le_one.trans hl
  have h₅ := pow_le_pow_right₀ hl (by decide : 2 ≤ 4)
  rw [Band.Frame.branch, charge,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_mul,
    Nat.cast_mul (α := ℝ) 3,Nat.cast_ofNat]
  apply (add_le_add (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 4))
    (mul_le_mul hd (mul_le_mul_of_nonneg_left h₂ (by norm_num : (0:ℝ) ≤ 3))
      (by positivity) (by positivity))).trans
  have h₆ := mul_le_mul_of_nonneg_left h₅
    (show 0 ≤ 64*(widthFactor C)^2*μ.occupancy by positivity)
  unfold bill
  linarith [show 0 ≤ depthFactor*(Real.log H)^4 by positivity]

end PlanarScale

end Barrier.Thermal.Band


