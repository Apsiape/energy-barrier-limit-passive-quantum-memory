import Barrier.FrameTree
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

def depth (H : ℝ) := ⌈Real.log (4*H)/Real.log 2⌉₊
def depthFactor := (Real.log 4+1)/Real.log 2 + 2

theorem depthFactor_pos : 0 < depthFactor := by
  have := Real.log_pos (by norm_num : (1:ℝ) < 4)
  have := Real.log_pos (by norm_num : (1:ℝ) < 2)
  unfold depthFactor
  positivity

theorem depth_ok (hH : 0 < H) (hn : (n:ℝ) ≤ 4*H) : n ≤ 2^depth H := by
  have h₂ := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have h := (div_le_iff₀ h₂).mp (Nat.le_ceil (Real.log (4*H)/Real.log 2))
  have hd : 4*H ≤ (2:ℝ)^depth H := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_pow]
    exact h
  exact_mod_cast hn.trans hd

theorem depth_le (hH : 0 < H) (hl : 1 ≤ Real.log H) :
    ((depth H+1:ℕ):ℝ) ≤ depthFactor * Real.log H := by
  have h₂ := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have h₄ := Real.log_pos (by norm_num : (1:ℝ) < 4)
  have hx : Real.log (4*H) = Real.log 4+Real.log H := Real.log_mul (by norm_num) hH.ne'
  have ha : Real.log (4*H) ≤ (Real.log 4+1)*Real.log H := by
    linarith [mul_le_mul_of_nonneg_left hl h₄.le]
  have hb : 0 ≤ Real.log (4*H)/Real.log 2 :=
    div_nonneg (by linarith) h₂.le
  rw [Nat.cast_add, Nat.cast_one, depthFactor, add_mul, div_mul_eq_mul_div]
  unfold depth
  linarith [Nat.ceil_lt_add_one hb,div_le_div_of_nonneg_right ha h₂.le]

end PlanarScale

end Barrier.Thermal.Band


