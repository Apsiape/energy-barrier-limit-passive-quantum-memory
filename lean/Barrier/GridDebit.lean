import Barrier.GridBridge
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

theorem sub_live (periodic : Bool) (loc : S → Point μ L) (R : Finset S) (a : G.Block) (hρ : State ρ) (t : ℝ) :
    let k := Tap.liveOrder (layoutEquiv periodic loc R a d)
    ρ.submatrix k k = RingRecord.live (vector (view periodic loc R a ρ) t) := by
  rw [view_eq]
  exact Tap.live_submatrix _ hρ t

set_option maxHeartbeats 400000 in
theorem blue_bound (Q : G.Answers d periodic loc R) (hρ : State ρ) (t : ℝ) (a : G.Block) :
    liveLoss (ledger Q hρ t) (left G.red Rᶜ) (left G.red R)
      (left G.red (body loc R a)) (left G.red (buffer periodic loc R a)) ≤
      localSum Q ρ t a := by
  let e := layoutEquiv periodic loc R a d
  have hg := recorded_live Q hρ t
  have ht := congrArg (fun σ : Alg d => σ.submatrix (Tap.liveOrder e) (Tap.liveOrder e)) hg
  exact Tap.live_charge (d := d) (m := labels Q) (recorded_state Q hρ t) R
    (contains periodic loc R a) (Q a) (view_state periodic loc R a hρ) t
    (basic d _) (margin periodic loc R a d) (basic d _)
    (Tap.liveOrder e) (live_order a) (ht.trans (sub_live periodic loc R a hρ t))

set_option maxHeartbeats 400000 in
theorem red_bound (Q : G.Answers d periodic loc R) (hρ : State ρ) (t : ℝ) (i : G.red) :
    let f := ledger Q hρ t
    let C := left G.red (patches periodic loc R i)
    let Y := right S ({i} : Finset G.red)
    let Z := right S (Finset.univ : Finset G.red)
    keptLoss f (left G.red Rᶜ) (left G.red R) C (left G.red (body loc R i.val)) Z Y +
      addedLoss f (left G.red Rᶜ) (left G.red R) C Z Y ≤ localSum Q ρ t i.val := by
  intro f C Y Z
  let r := single (labels Q) i
  let s := others (labels Q) i
  let v := basic d (patches periodic loc R i)ᶜ
  have h₁ := added_eq (d := d) (m := labels Q) (recorded_state Q hρ t) R
    (pad periodic loc R i.val d) v r s (order Q i) (order_read Q i)
  let k := (Tap.move _ _ _ _ _ _ _ _ _).trans (order Q i)
  have h₂ := kept_eq (d := d) (m := labels Q) (recorded_state Q hρ t) R
    (contains periodic loc R i.val) (basic d _) (margin periodic loc R i.val d) v r s k
    (order_read Q i)
  have hu := Tap.paired_costs (Q i.val) (far Q i) (vector_pure
    (view_state periodic loc R i.val hρ) t).1
  have hh := one_record Q hρ t i
  change (recorded Q ρ t).submatrix (order Q i) (order Q i) = _ at hh
  apply (add_le_add h₂.le h₁.le).trans
  have he := Tap.trim_submatrix (recorded Q ρ t) (order Q i)
  dsimp only at he
  rw [hh] at he
  refine le_trans (le_of_eq (congrArg₂ (· + ·) (congrArg cmi he) (congrArg cmi hh))) ?_
  exact hu

end Layout

end Barrier.Grid


