import Barrier.GridRemainder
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

theorem assembly (hh : Physical μ L periodic loc H R) :
    (ledger Q hρ t).loss (left G.red R) (right S Finset.univ)
      (left G.red Rᶜ ∪ right S Finset.univ) ≤
      2 * (rest G loc R).card * (μ.dim:ℝ) + amount t Q ρ := by
  let X := G.part loc R
  let P := G.padded periodic loc R
  have hp (i) : X i ⊆ P i := Joined.inside G.red (contains periodic loc R i)
  have ht (i) : P i ⊆ left G.red R := Joined.inside G.red zone_sub
  have hz : Disjoint (left G.red Rᶜ ∪ left G.red R) (G.red.biUnion (ticket S)) := by
    rw [tickets,sides]
    exact lr
  have ha := quantum ((recorded_state Q hρ t).relabel (Joined.split d (labels Q)))
    (x := X) (p := P) (ld G.red disjoint_compl_left) hz (G.separate loc R)
    (fun i _ => hp i) (fun i _ => hp i) (fun i _ => ht i) (fun i _ => ht i)
    (G.divided periodic loc R true) (G.divided periodic loc R false) (G.ticket_disjoint S)
  dsimp only at ha
  rw [tickets] at ha
  apply ha.trans
  rw [← total_cost,← add_assoc,mul_assoc]
  refine add_le_add (add_le_add (mul_le_mul_of_nonneg_left (skipped_log Q hh)
    (by norm_num)) (Finset.sum_le_sum fun i hi => ?_)) (Finset.sum_le_sum fun i _ => ?_)
  · rw [ticket,dite_eq_left hi]
    exact red_bound Q hρ t ⟨i,hi⟩
  · exact blue_bound Q hρ t i

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

theorem assembled (Q : G.Answers d periodic loc R) (hρ : State ρ) (t : ℝ)
    (hh : Physical μ L periodic loc H R)
    (a : Register d R A) (b : Register d Rᶜ B) :
    let k := outputOrder (labels Q) a b
    cmi ((recorded Q ρ t).submatrix k k) ≤
      2 * (rest G loc R).card * (μ.dim:ℝ) + amount t Q ρ := by
  exact (system_eq (m := labels Q) (recorded_state Q hρ t) a b).symm.trans_le
    (assembly Q hρ t hh)

end Layout

end Barrier.Grid


