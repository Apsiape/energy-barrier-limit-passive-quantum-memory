import Barrier.ResolutionBlock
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

open Block
variable {ℓ : S → ℕ}

theorem Prepared.remove (q : Prepared μ H w k)
    (hh : Physical μ L periodic loc h R) (hl : Lipschitz periodic loc R ℓ)
    (hm : m = steps μ k H * (100*w))
    (hn : ((below R ℓ (47*m)).card:ℝ) ≤ amount μ * H^μ.D) :
    Single (below R ℓ 0) (below R ℓ m) (below R ℓ (47*m))
      (boltz (1/(2*k)) (μ.β • energy h)) (2*k) Remote.bill := by
  obtain ⟨_,_,_,_,he⟩ := (q.ready _ hn).recovery
  subst m
  apply Remote.remove hh hl q.power he.thick (span_ge μ q.power q.log _) he.ready
  apply q.isolated hh hl _ (Finset.filter_subset _ _) (below_mono _ _ (Nat.zero_le _))
  apply le_trans _ hn
  exact Nat.cast_le.mpr (Finset.card_le_card (below_mono _ _ (by omega)))

theorem Prepared.available (q : Prepared μ H w k)
    (hh : Physical μ L periodic loc h R) (hv : PieceShape μ L w H V)
    (hm : m = steps μ k H * (100*w))
    (hf : Wide.width w (Wide.levels H) m ≤ ⌊4*H⌋₊) :
    Available periodic loc h R (tests periodic loc R V (Wide.reach w (Wide.levels H) m)) m (2*k) := by
  have hu := (shape_budget hh hv q.positive hf).2
  apply Wide.available (Finset.filter_subset _ _) (Nat.le_floor hu)
  intro ℓ hl hn
  exact q.remove hh hl hm ((Nat.cast_le.mpr hn).trans
    (Nat.floor_le (mul_nonneg (amount_nn μ) (pow_nonneg (zero_le_one.trans q.positive) _))))

end Barrier.Resolution


