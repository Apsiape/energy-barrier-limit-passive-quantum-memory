import Barrier.WideReach
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
open TwoD TwoD.B
namespace Barrier.Wide
open Thermal Thermal.Band Propagation
open Planar Schatten Visible
set_option linter.unusedSectionVars false
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S} {h : Interaction d}
variable {μ : Micro} {L : ℕ} {periodic : Bool} {loc : S → Point μ L}
variable {R P U : Finset S} {i j : Fin μ.D} {a b : Point μ L} {x y : S} {M N : Finset S} {r s t u k g w m n l : ℕ} {p : ℝ}


open Shell Shell.Plane Thermal.Band.PlanarScale
variable {V : Set (Point μ L)} {c H : ℝ}

def side (H : ℝ) := 2*⌊4*H⌋₊
def levels (H : ℝ) := PlanarScale.depth H + 1
def reach (w l m : ℕ) := 16*w + (l+1)*m
def width (w l m : ℕ) := 216*w + (l+48)*m
def amount (μ : Micro) : ℝ := 36^μ.D * μ.occupancy

theorem levels_ok (hp : 0 < H) : side H ≤ 2^levels H := by
  rw [side,levels,pow_succ']
  exact Nat.mul_le_mul_left 2 (depth_ok hp (Nat.floor_le (by positivity)))

theorem reach_le (w l m : ℕ) : reach w l m + 47*m ≤ width w l m := by
  unfold reach width
  rw [add_mul,add_mul]
  omega

theorem amount_nn (μ : Micro) : 0 ≤ amount μ := by unfold amount; positivity

theorem price_box (hh : Physical μ L periodic loc h R) (hb : Box periodic loc P a (side H))
    (hH : 1 ≤ H) : (P.card:ℝ) ≤ amount μ * H^μ.D := by
  have hn : 0 < H := zero_lt_one.trans_le hH
  have hs : (side H:ℝ) ≤ 8*H := by
    unfold side
    push_cast
    linarith [Nat.floor_le (show 0 ≤ 4*H by positivity)]
  have he : 4*((side H:ℝ)+1) ≤ 36*H := by linarith
  apply (Nat.cast_le (α := ℝ) |>.mpr (hb.card hh)).trans
  rw [amount,mul_right_comm,← mul_pow]
  push_cast
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) he _) (by positivity)

theorem shape_budget (hh : Physical μ L periodic loc h R) (hv : PieceShape μ L w H V)
    (hH : 1 ≤ H) (hs : width w l m ≤ ⌊4*H⌋₊) :
    let U := tests periodic loc R V (reach w l m)
    (U.card:ℝ) ≤ amount μ * H^μ.D ∧
      ((pad periodic loc R U (47*m)).card:ℝ) ≤ amount μ * H^μ.D := by
  obtain ⟨a,b,he⟩ := shape periodic hv
  have hr := (reach_le w l m).trans hs
  exact ⟨price_box hh (tests_box he (by omega)) hH,price_box hh (tests_outer he hr) hH⟩

end Barrier.Wide


