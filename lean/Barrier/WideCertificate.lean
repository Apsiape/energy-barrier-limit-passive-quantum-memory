import Barrier.WideBudget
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

theorem certificate (hh : Physical μ L periodic loc h R) (hv : PieceShape μ L w H V)
    (hH : 1 ≤ H) (hm : 0 < m) (hs : width w (levels H) m ≤ ⌊4*H⌋₊)
    (hav : Available periodic loc h R (tests periodic loc R V (reach w (levels H) m)) m p) :
    let U := tests periodic loc R V (reach w (levels H) m)
    let P := zone periodic loc R (occupied loc R V) (w:ℝ) 15
    let u := width w (levels H) m
    WideTree U μ.D p (μ.β • energy h) Remote.bill P (levels H+1)
      (budget μ (side H) u) := by
  obtain ⟨a,b,he⟩ := shape periodic hv
  have hr := (reach_le w (levels H) m).trans hs
  have hb : Box periodic loc (tests periodic loc R V (reach w (levels H) m)) a (side H) :=
    tests_box he (by omega)
  dsimp only
  rw [zone_pad]
  apply sharp_tree hh hav hb (levels_ok (zero_lt_one.trans_le hH)) hm pad_sub
    (pad_tests (by unfold reach; omega)) (fun _ hx => face_pad he hx)
  unfold width
  rw [add_mul,add_mul]
  omega

end Barrier.Wide


