import Barrier.WideTools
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


theorem grid (hh : Physical μ L periodic loc h R) (V : Fin μ.D → Finset (Fin L))
    (he : ∀ x ∈ P, ∀ i, loc x i ∈ V i) :
    P.card ≤ (∏ i, (V i).card) * μ.occupancy := by
  let B : Finset (Point μ L) := Fintype.piFinset V
  let f (z : Point μ L) := Finset.univ.filter fun x => loc x = z
  have hs : P ⊆ B.biUnion f := fun x hx =>
    Finset.mem_biUnion.mpr ⟨loc x,Fintype.mem_piFinset.mpr (he x hx),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩
  have hn (z : Point μ L) : (f z).card ≤ μ.occupancy := hh.bounds.1 z
  rw [← Fintype.card_piFinset]
  exact (Finset.card_le_card hs).trans (Finset.card_biUnion_le_card_mul _ _ _ fun z _ => hn z)

def Box (periodic : Bool) (loc : S → Point μ L) (P : Finset S) (a : Point μ L) (n : ℕ) :=
  ∀ x ∈ P, Near periodic a (loc x) n

theorem Box.pad (hb : Box periodic loc P a n) (he : M ⊆ Wide.pad periodic loc R P r)
    (hn : n+r ≤ u) : Box periodic loc M a u := by
  intro x hx
  obtain ⟨_,y,hy,ht⟩ := mem_pad.mp (he hx)
  exact (hb _ hy).trans ht hn

theorem Box.mono (hb : Box periodic loc P a n) (he : M ⊆ P) :
    Box periodic loc M a n := fun _ hx => hb _ (he hx)

theorem Box.card (hb : Box periodic loc P a n) (hh : Physical μ L periodic loc h R) :
    P.card ≤ (4*(n+1))^μ.D * μ.occupancy := by
  let V (j : Fin μ.D) := coordBall periodic (a j) n
  apply (grid hh V (fun x hx j => Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb x hx j⟩)).trans
  apply Nat.mul_le_mul_right
  simpa using (Finset.prod_le_prod (s := Finset.univ) (fun j _ =>
    coordBall_card periodic (a j) n))

end Barrier.Wide


