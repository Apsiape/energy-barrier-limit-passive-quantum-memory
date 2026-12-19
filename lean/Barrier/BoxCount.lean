import Barrier.BoxCover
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

theorem axes_pair (hD : μ.D = 2) (i : Bool) (j : Fin μ.D) :
    j = fixed μ i ∨ j = fixed μ (!i) := by
  have hj := axis_cases hD j
  cases i <;> simp [fixed] <;> tauto

def coordBall (periodic : Bool) (a : Fin L) (r : ℕ) :=
  Finset.univ.filter fun z => distAxis periodic a z ≤ r

theorem coordBall_card (periodic : Bool) (a : Fin L) (r : ℕ) :
    (coordBall periodic a r).card ≤ 4*(r+1) := by
  let f : (Bool × Bool) × Fin (r+1) → Fin L := fun v => offsetSite a v.2.val v.1
  have h : coordBall periodic a r ⊆ Finset.univ.image f := by
    intro x hx
    obtain ⟨v,hv⟩ := site_offset periodic a x
    exact Finset.mem_image.mpr ⟨(v,⟨_,Nat.lt_succ_of_le (Finset.mem_filter.mp hx).2⟩),
      Finset.mem_univ _,hv⟩
  apply (Finset.card_le_card h).trans
  apply Finset.card_image_le.trans
  simp

theorem grid_count (hD : μ.D = 2) (hh : Physical μ L periodic loc h R)
    (i : Bool) (X Y : Finset (Fin L))
    (hu : ∀ z ∈ U, loc z (fixed μ i) ∈ X ∧ loc z (fixed μ (!i)) ∈ Y) :
    U.card ≤ X.card*Y.card*μ.occupancy := by
  let f (v : Fin L × Fin L) := U.filter fun z =>
    loc z (fixed μ i) = v.1 ∧ loc z (fixed μ (!i)) = v.2
  have hm : Multiplicity loc μ.occupancy := hh.bounds.1
  have hf : ∀ v, (f v).card ≤ μ.occupancy := by
    intro v
    refine fiber_bound hm _ ?_
    intro y hy z hz
    have h₁ := (Finset.mem_filter.mp hy).2
    have h₂ := (Finset.mem_filter.mp hz).2
    funext j
    rcases axes_pair hD i j with rfl|rfl
    · exact h₁.1.trans h₂.1.symm
    · exact h₁.2.trans h₂.2.symm
  have hs : U ⊆ (X ×ˢ Y).biUnion f :=
    fun z hz => Finset.mem_biUnion.mpr ⟨(loc z (fixed μ i),loc z (fixed μ (!i))),
      Finset.mem_product.mpr (hu z hz),Finset.mem_filter.mpr ⟨hz,rfl,rfl⟩⟩
  rw [← Finset.card_product]
  exact (Finset.card_le_card hs).trans (Finset.card_biUnion_le_card_mul _ _ _ fun v _ => hf v)

def volume (μ : Micro) (s t : ℕ) := 4*(s+1)*(4*(t+1))*μ.occupancy

theorem box_count (hD : μ.D = 2) (hh : Physical μ L periodic loc h R)
    (i : Bool) (a b : Fin L) (s t : ℕ) :
    (box periodic loc R i a b s t).card ≤ volume μ s t := by
  apply le_trans _ (Nat.mul_le_mul_right μ.occupancy
    (Nat.mul_le_mul (coordBall_card periodic a s) (coordBall_card periodic b t)))
  apply grid_count hD hh i
  intro z hz
  obtain ⟨_,h₁,h₂⟩ := mem_box.mp hz
  exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h₁⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,h₂⟩⟩

end Barrier.Thermal.Band


