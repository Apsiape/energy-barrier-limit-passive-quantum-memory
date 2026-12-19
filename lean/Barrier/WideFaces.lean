import Barrier.WideStrip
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


def face (periodic : Bool) (loc : S → Point μ L) (P : Finset S) (a b : Point μ L)
    (s m : ℕ) (i : Fin μ.D) :=
  P.filter fun x => OnFace periodic a b (loc x) i s ∧
    ∀ j, i ≠ j → ¬ OnFace periodic a b (loc x) j (s+47*m)

def corner (periodic : Bool) (loc : S → Point μ L) (P : Finset S) (a b : Point μ L)
    (u : ℕ) (v : Fin μ.D × Fin μ.D) :=
  P.filter fun x => v.1 ≠ v.2 ∧ OnFace periodic a b (loc x) v.1 u ∧
    OnFace periodic a b (loc x) v.2 u

def joint (periodic : Bool) (loc : S → Point μ L) (P : Finset S) (a b : Point μ L)
    (u : ℕ) := Finset.univ.biUnion (corner periodic loc P a b u)

theorem face_sub : face periodic loc P a b s m i ⊆ P := Finset.filter_subset _ _

theorem joint_sub : joint periodic loc P a b u ⊆ P := by
  intro x hx
  obtain ⟨_,_,he⟩ := Finset.mem_biUnion.mp hx
  exact (Finset.mem_filter.mp he).1

theorem face_far (hne : i ≠ j) :
    Disjoint (pad periodic loc R (face periodic loc P a b s m i) (47*m))
      (face periodic loc P a b s m j) := by
  apply Finset.disjoint_left.mpr
  intro x hx hx'
  obtain ⟨_,y,hy,he⟩ := mem_pad.mp hx
  exact (Finset.mem_filter.mp hy).2.2 j hne
    ((Finset.mem_filter.mp hx').2.1.move he.symm le_rfl)

theorem joint_count (hh : Physical μ L periodic loc h R) (hb : Box periodic loc P a n)
    (b : Point μ L) (u : ℕ) :
    (joint periodic loc P a b u).card ≤ μ.D^2 * charge μ n u := by
  have he : (Finset.univ : Finset (Fin μ.D × Fin μ.D)).card = μ.D^2 := by simp [pow_two]
  rw [← he]
  apply Finset.card_biUnion_le_card_mul
  rintro ⟨i,j⟩ _
  by_cases hne : i = j
  · simp [corner,hne]
  exact corner_count hh (hb.mono (Finset.filter_subset _ _)) hne
    (fun x hx => (Finset.mem_filter.mp hx).2.2.1) (fun x hx => (Finset.mem_filter.mp hx).2.2.2)

end Barrier.Wide


