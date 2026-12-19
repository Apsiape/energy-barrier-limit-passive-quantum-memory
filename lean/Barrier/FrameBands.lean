import Barrier.StripTree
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

namespace Frame
variable {E : Bool → Bool → Fin L} {d₁ d₂ : Bool} {z : S}

def edge (periodic : Bool) (e : Bool → Fin L) (s : ℕ) (x : Fin L) : Prop :=
  ∃ j, distAxis periodic (e j) x ≤ s

def span (periodic : Bool) (e : Bool → Fin L) (s : ℕ) (x : Fin L) : Prop :=
  edge periodic e s x ∨ ((e false).val ≤ x.val ∧ x.val ≤ (e true).val)

def frame (periodic : Bool) (loc : S → Point μ L) (R : Finset S)
    (E : Bool → Bool → Fin L) (s u : ℕ) :=
  R.filter fun z => ∃ i, edge periodic (E i) u (loc z (fixed μ i)) ∧
    span periodic (E (!i)) s (loc z (fixed μ (!i)))

theorem mem_frame :
    z ∈ frame periodic loc R E s u ↔ z ∈ R ∧ ∃ i,
      edge periodic (E i) u (loc z (fixed μ i)) ∧
      span periodic (E (!i)) s (loc z (fixed μ (!i))) := Finset.mem_filter

theorem frame_mono (hs : s ≤ u) :
    frame periodic loc R E s s ⊆ frame periodic loc R E s u := by
  intro z hz
  obtain ⟨hr,i,⟨j,he⟩,ht⟩ := mem_frame.mp hz
  exact mem_frame.mpr ⟨hr,i,⟨j,he.trans hs⟩,ht⟩

def corners (periodic : Bool) (loc : S → Point μ L) (R : Finset S)
    (E : Bool → Bool → Fin L) (t : ℕ) :=
  R.filter fun z => ∀ i, edge periodic (E i) t (loc z (fixed μ i))

theorem corner_mem (hr : z ∈ R) (hs : s ≤ t)
    (hx : edge periodic (E i) s (loc z (fixed μ i)))
    (hy : edge periodic (E (!i)) t (loc z (fixed μ (!i)))) :
    z ∈ corners periodic loc R E t := by
  refine Finset.mem_filter.mpr ⟨hr,fun k => ?_⟩
  rcases (show k=i ∨ k=(!i) by cases i <;> cases k <;> simp) with rfl|rfl
  · obtain ⟨j,hj⟩ := hx
    exact ⟨j,hj.trans hs⟩
  · exact hy

theorem corner_count (hD : μ.D = 2) (hh : Physical μ L periodic loc h R)
    (E : Bool → Bool → Fin L) (t : ℕ) :
    (corners periodic loc R E t).card ≤ 4*volume μ t t := by
  let f (v : Bool × Bool) := box periodic loc R true (E true v.1) (E false v.2) t t
  have hs : corners periodic loc R E t ⊆ Finset.univ.biUnion f := by
    intro z hz
    obtain ⟨hr,ht⟩ := Finset.mem_filter.mp hz
    obtain ⟨j,hj⟩ := ht true
    obtain ⟨k,hk⟩ := ht false
    exact Finset.mem_biUnion.mpr ⟨(j,k),Finset.mem_univ _,mem_box.mpr ⟨hr,hj,hk⟩⟩
  apply (Finset.card_le_card hs).trans
  apply (Finset.card_biUnion_le_card_mul _ _ (volume μ t t) (fun _ _ =>
    box_count hD hh _ _ _ _ _)).trans
  simp

end Frame

end Barrier.Thermal.Band


