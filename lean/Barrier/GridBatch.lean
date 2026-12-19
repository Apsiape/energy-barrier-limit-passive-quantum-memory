import Barrier.TapFactor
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

open Assembly Assembly.Tap

def red (G : Layout μ L h w) := Finset.univ.filter fun a : G.Block => side a = true

def blue (G : Layout μ L h w) := Finset.univ.filter fun a : G.Block => side a = false

def patches (periodic : Bool) (loc : S → Point μ L) (R : Finset S) (i : G.red) :=
  buffer periodic loc R i.val

def sensors (periodic : Bool) (loc : S → Point μ L) (R : Finset S) (i : G.red) :=
  border periodic loc R i.val 4 6

theorem sensors_sub (periodic : Bool) (loc : S → Point μ L) (R : Finset S) (i : G.red) :
    sensors periodic loc R i ⊆ patches periodic loc R i := by
  intro x hx
  exact zone_mono (Nat.cast_nonneg _) (show 6 ≤ 10 by decide) (mem_gap.mp hx).1

theorem red_apart (periodic : Bool) (loc : S → Point μ L) (R : Finset S)
    (i j : G.red) (hne : i ≠ j) :
    Disjoint (patches periodic loc R i) (patches periodic loc R j) :=
  buffer_disjoint _ _ _ ((Finset.mem_filter.mp i.property).2.trans
    (Finset.mem_filter.mp j.property).2.symm) (fun e => hne (Subtype.ext e))

variable (Q : G.Answers d periodic loc R)

def chosen (i : G.red) : POVM (Piece d (sensors periodic loc R i)) := Q i.val

abbrev Label (Q : G.Answers d periodic loc R) := Table.Words (chosen Q)

def batch : Table (Config d) (Label Q) :=
  Batch.all (W := sensors (G := G) periodic loc R) (chosen Q)

def far (i : G.red) := Batch.outside (W := sensors (G := G) periodic loc R)
  (P := patches periodic loc R) (chosen Q) i (sensors_sub periodic loc R i)

def codes (i : G.red) := Batch.split (W := sensors (G := G) periodic loc R) (chosen Q) i

def recorded (ρ : Alg d) (t : ℝ) := (batch Q).scan (doubled (edgePower ρ t))

theorem recorded_state (hρ : State ρ) (t : ℝ) : State (recorded Q ρ t) :=
  (batch Q).scan_state (doubled_pure (edgePower_unit hρ t)).1

theorem recorded_live (hρ : State ρ) (t : ℝ) : dropR (recorded Q ρ t) = ρ :=
  ((batch Q).forget _).trans ((doubled_live _).trans (edgePower_gram hρ t).1)

theorem aligned (i : G.red) :
    factors (Q i.val) (far Q i) (batch Q) (layoutEquiv periodic loc R i.val d) (codes Q i) :=
  align (N := sensors (G := G) periodic loc R) (U := patches periodic loc R) (chosen Q)
    (sensors_sub periodic loc R) (red_apart periodic loc R) i (unused periodic loc R i.val d)
      (layoutEquiv periodic loc R i.val d) (fun _ => rfl)

theorem one_record (hρ : State ρ) (t : ℝ) (i : G.red) :
    let e := reading (Q i.val) (layoutEquiv periodic loc R i.val d) (codes Q i)
    (recorded Q ρ t).submatrix e e =
      (far Q i).keep (extra (Q i.val) (vector (view periodic loc R i.val ρ) t)) :=
  reading_eq _ _ _ _ _ (aligned Q i) hρ t

end Layout

end Barrier.Grid


