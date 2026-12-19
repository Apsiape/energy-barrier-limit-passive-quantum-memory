import Barrier.FrameMerge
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

def indices (periodic : Bool) (E : Bool → Bool → Fin L) (s w : ℕ) :=
  Finset.univ.filter fun v : Bool × Bool => keep periodic (E v.1) s w v.2 ∧
    trim s w ≤ half (E (!v.1))

def face (periodic : Bool) (loc : S → Point μ L) (R : Finset S)
    (E : Bool → Bool → Fin L) (s w r : ℕ) (v : Bool × Bool) :=
  box periodic loc R v.1 (E v.1 v.2) (mid (E (!v.1)))
    (breadth periodic (E v.1) s w+r) (radius (E (!v.1)) s w+r)

theorem indices_card (periodic : Bool) (E : Bool → Bool → Fin L) (s w : ℕ) :
    (indices periodic E s w).card ≤ 4 := by
  apply (Finset.card_filter_le _ _).trans
  simp

theorem cover (hw : 0 < w) (hJ : J ⊆ frame periodic loc R E s s) :
    J ⊆ J ∩ corners periodic loc R E (trim s w+1) ∪
      (indices periodic E s w).biUnion (face periodic loc R E s w 0) := by
  intro z hz
  obtain ⟨hr,i,hx,hy⟩ := mem_frame.mp (hJ hz)
  by_cases he : edge periodic (E (!i)) (trim s w+1) (loc z (fixed μ (!i)))
  · exact Finset.mem_union_left _ (Finset.mem_inter.mpr
      ⟨hz,corner_mem hr (by unfold trim reach; omega) hx he⟩)
  obtain ⟨ha,hb⟩ := mid_covers hw hy he
  obtain ⟨j,hk,hj⟩ := merge w hx
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(i,j),
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk,ha⟩,mem_box.mpr ⟨hr,hj,hb⟩⟩)

theorem face_disjoint (hw : 0 < w) {v v' : Bool × Bool}
    (hv : v ∈ indices periodic E s w) (hv' : v' ∈ indices periodic E s w) (hne : v ≠ v') :
    Disjoint (face periodic loc R E s w w v) (face periodic loc R E s w w v') := by
  obtain ⟨hk,ha⟩ := (Finset.mem_filter.mp hv).2
  obtain ⟨hk',_⟩ := (Finset.mem_filter.mp hv').2
  apply Finset.disjoint_left.mpr
  intro z hz hz'
  obtain ⟨_,hx,hy⟩ := mem_box.mp hz
  have hx' := (mem_box.mp hz').2.1
  by_cases hi : v.1 = v'.1
  · rw [← hi] at hk' hx'
    exact hne (Prod.ext hi (distinct hk hk' hx hx'))
  have hi' : v'.1 = (!v.1) := by
    cases h₁ : v.1 <;> cases h₂ : v'.1 <;> simp_all
  rw [hi'] at hx'
  exact (middle_far hw ha hy v'.2).not_ge (hx'.trans
    (Nat.add_le_add_right (breadth_le _ _ _ _) _))

end Frame

end Barrier.Thermal.Band


