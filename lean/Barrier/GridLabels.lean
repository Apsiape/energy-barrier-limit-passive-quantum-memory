import Barrier.TapOrder
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
open TwoD TwoD.B
namespace Barrier.Grid
open Shell Shell.Plane Propagation
set_option linter.unusedSectionVars false
variable {μ : Micro} {L n h w r : ℕ} {periodic : Bool} {x y : Fin L} {i j : Fin n}
  {p q : Point μ L} {V U : Set (Point μ L)} {c b : Bool}

namespace Layout
open Schatten
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S} {H : Interaction d}
  {loc : S → Point μ L} {R : Finset S} {z : S}
variable {G : Layout μ L h w}

open Register RingRecord DoubleCut
variable {ρ : Alg d} {C₀ c₀ : ℝ}

open Assembly Assembly.Joined
variable (Q : G.Answers d periodic loc R) (hρ : State ρ) (t : ℝ)

def labels : Sites G.red where
  dim i := (Q i.val).count
  pos i := by
    let : Nonempty (Piece d (sensors periodic loc R i)) :=
      ⟨fun x => ⟨0,d.pos x.val⟩⟩
    have := (Table.ofPOVM (chosen Q i)).nonempty
    exact Fin.pos_iff_nonempty.mpr this

def ledger (Q : G.Answers d periodic loc R) (hρ : State ρ) (t : ℝ) :=
  jointProfile (d := d) (m := labels Q) (recorded_state Q hρ t)

def order (i : G.red) :=
  Tap.reading (Q i.val) (layoutEquiv periodic loc R i.val d) (codes Q i)

theorem order_read (i : G.red) (u : Config d) (v : Config (labels Q)) :
    order Q i (v i,(pad periodic loc R i.val d).read u,
      restrictCfg (patches periodic loc R i)ᶜ u,(others (labels Q) i).read v) = (u,v) := by
  exact Prod.ext ((layoutEquiv periodic loc R i.val d).apply_symm_apply u)
    ((codes Q i).symm_apply_apply v)

theorem live_order (a : G.Block) (u : Config d) :
    Tap.liveOrder (layoutEquiv periodic loc R a d)
      (restrictCfg (body loc R a) u,(margin periodic loc R a d).read u,
        restrictCfg (buffer periodic loc R a)ᶜ u) = u :=
  (layoutEquiv periodic loc R a d).apply_symm_apply _

def localSum (Q : G.Answers d periodic loc R) (ρ : Alg d) (t : ℝ) (a : G.Block) :=
  RingRecord.cost (Q a) (vector (view periodic loc R a ρ) t)

end Layout

end Barrier.Grid


