import Barrier.TreeWidths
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

def area (μ : Micro) := 400*(μ.occupancy:ℝ)
def countFactor (μ : Micro) := area μ*μ.z

theorem area_nonneg (μ : Micro) : 0 ≤ area μ := by unfold area; positivity

theorem volume_le {A B : ℝ} (μ : Micro)
    (hs : ((s+1:ℕ):ℝ) ≤ A) (ht : ((t+1:ℕ):ℝ) ≤ B) :
    (volume μ s t:ℝ) ≤ 16*A*B*μ.occupancy := by
  have hA := (Nat.cast_nonneg _).trans hs
  have hB := (Nat.cast_nonneg _).trans ht
  calc
    _ = 16*((s+1:ℕ):ℝ)*((t+1:ℕ):ℝ)*μ.occupancy := by unfold volume; push_cast;ring
    _ ≤ _ := by gcongr

theorem area_bound (μ : Micro) (hs : ((s+1:ℕ):ℝ) ≤ 5*H)
    (ht : ((t+1:ℕ):ℝ) ≤ 5*H) :
    (volume μ s t:ℝ) ≤ area μ*H^2 := by
  exact (volume_le μ hs ht).trans_eq (by unfold area; ring)

theorem size_bound (μ : Micro) (hn : (n:ℝ) ≤ 4*H)
    (hu : ((u+2*w+1:ℕ):ℝ) ≤ H) :
    (volume μ (u+2*w) (n+2*w):ℝ)*μ.z ≤ countFactor μ*H^2 := by
  have h₁ : ((u+2*w+1:ℕ):ℝ) ≤ 5*H := by linarith [Nat.cast_nonneg (α := ℝ) (u+2*w+1)]
  have h₂ : ((n+2*w+1:ℕ):ℝ) ≤ 5*H := by
    push_cast at hu ⊢
    linarith [Nat.cast_nonneg (α := ℝ) u]
  apply (mul_le_mul_of_nonneg_right (area_bound μ h₁ h₂) (Nat.cast_nonneg μ.z)).trans_eq
  unfold countFactor
  ring

theorem sqrt_bound (hH : 0 < H) (hv : (U.card:ℝ) ≤ area μ*H^2) :
    Real.sqrt U.card ≤ Real.sqrt (area μ)*H := by
  apply (Real.sqrt_le_sqrt hv).trans_eq
  rw [Real.sqrt_mul (area_nonneg μ),Real.sqrt_sq hH.le]

end PlanarScale

end Barrier.Thermal.Band


