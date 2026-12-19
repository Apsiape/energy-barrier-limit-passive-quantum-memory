import Barrier.ResolutionRemove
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

def countRate (μ : Micro) (C c : ℝ) := ceiling μ C * (c+1)^μ.D
def spanRate (μ : Micro) (C c : ℝ) :=
  (((μ.D:ℝ)+1)*(2*countRate μ C c)+1) * (100*(c+1))

theorem span_le (hC : threshold μ ≤ C) (hc : 0 < c) (hl : 1 ≤ Real.log H)
    (hw : 1 ≤ (Plane.width c H:ℝ)) :
    (span μ C c H:ℝ) ≤ spanRate μ C c * (Real.log H)^(μ.D+2) := by
  have hp := zero_lt_one.trans_le hl
  have ht := ceiling_pos hC
  have h₀ : (Plane.width c H:ℝ) ≤ (c+1)*Real.log H := Nested.Growth.width_le hc hl
  have hk : (multiple μ C (Plane.width c H):ℝ) ≤ countRate μ C c * (Real.log H)^μ.D := by
    apply (bounds hC hw).2.trans
    rw [countRate,mul_assoc,← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₀ _) ht.le
  have hu : (steps μ (multiple μ C (Plane.width c H)) H:ℝ) ≤
      (((μ.D:ℝ)+1)*(2*countRate μ C c)+1) * (Real.log H)^(μ.D+1) := by
    unfold steps
    apply (Nat.ceil_lt_add_one (by positivity)).le.trans
    conv_rhs => rw [add_one_mul]
    apply add_le_add _ (one_le_pow₀ hl)
    rw [pow_succ]
    calc
      _ ≤ ((μ.D:ℝ)+1)*(2*(countRate μ C c * (Real.log H)^μ.D))*Real.log H := by gcongr
      _ = _ := by ring
  unfold span spanRate
  push_cast
  apply (mul_le_mul hu (mul_le_mul_of_nonneg_left h₀ (by norm_num : (0:ℝ) ≤ 100))
    (by positivity) ((Nat.cast_nonneg _).trans hu)).trans_eq
  rw [pow_succ _ (μ.D+1)]
  ring

end Barrier.Resolution


