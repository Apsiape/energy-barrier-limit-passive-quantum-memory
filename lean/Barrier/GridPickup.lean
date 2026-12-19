import Barrier.GridDebit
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

def ticket (S : Type) [DecidableEq S] (a : G.Block) : Finset (S ⊕ ↥G.red) :=
  if ha : a ∈ G.red then right S ({⟨a,ha⟩} : Finset G.red) else ∅

theorem tickets (G : Layout μ L h w) (S : Type) [Fintype S] [DecidableEq S] :
    G.red.biUnion (ticket S) = right S (Finset.univ : Finset G.red) := by
  ext x
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨a,ha,hx⟩
    rw [ticket,dite_eq_left ha] at hx
    exact (Finset.image_mono _ (Finset.subset_univ _)) hx
  · cases x with
    | inl i => exact fun hx => False.elim (right_out hx)
    | inr i =>
      intro _
      refine ⟨i.val,i.property,?_⟩
      rw [ticket,dite_eq_left i.property,right_mem]
      exact Finset.mem_singleton_self _

theorem ticket_disjoint (G : Layout μ L h w) (S : Type) [Fintype S] [DecidableEq S] :
    (G.red : Set G.Block).PairwiseDisjoint (ticket S) := by
  intro i hi j hj he
  change i ∈ G.red at hi
  change j ∈ G.red at hj
  change Disjoint (ticket S i) (ticket S j)
  rw [ticket,ticket,dite_eq_left hi,dite_eq_left hj]
  exact rd S (Finset.disjoint_singleton.mpr fun e => he (congrArg Subtype.val e))

def part (G : Layout μ L h w) (loc : S → Point μ L) (R : Finset S) (a : G.Block) :=
  left G.red (body loc R a)

def padded (G : Layout μ L h w) (periodic : Bool) (loc : S → Point μ L) (R : Finset S)
    (a : G.Block) := left G.red (buffer periodic loc R a)

theorem separate (G : Layout μ L h w) (loc : S → Point μ L) (R : Finset S) :
    Disjoint (G.red.biUnion (G.part loc R)) (G.blue.biUnion (G.part loc R)) := by
  rw [Finset.disjoint_left]
  intro x hx hy
  obtain ⟨i,hi,hx⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨j,hj,hy⟩ := Finset.mem_biUnion.mp hy
  have hn : i ≠ j := by
    rintro rfl
    have he := (Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hj).2
    contradiction
  exact Finset.disjoint_left.mp (ld G.red (body_disjoint loc R hn)) hx hy

theorem divided (G : Layout μ L h w) (periodic : Bool) (loc : S → Point μ L)
    (R : Finset S) (c : Bool) :
    ((Finset.univ.filter fun a : G.Block => side a = c) : Set G.Block).PairwiseDisjoint
      (G.padded periodic loc R) := by
  intro i hi j hj hn
  exact ld G.red (buffer_disjoint periodic loc R
    ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm) hn)

end Layout

end Barrier.Grid


