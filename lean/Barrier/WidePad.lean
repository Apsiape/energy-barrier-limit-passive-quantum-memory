import Barrier.WideDistance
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


def Near (periodic : Bool) (a b : Point μ L) (r : ℕ) :=
  ∀ j, distAxis periodic (a j) (b j) ≤ r

theorem Near.trans (ha : Near periodic a b s) {c : Point μ L} (hb : Near periodic b c t)
    (hu : s+t ≤ u) : Near periodic a c u :=
  fun i => (axis_tri _ _ _ _).trans ((Nat.add_le_add (ha i) (hb i)).trans hu)

theorem Near.symm (ha : Near periodic a b s) : Near periodic b a s :=
  fun i => by rw [axis_symmetric]; exact ha i

def pad (periodic : Bool) (loc : S → Point μ L) (R P : Finset S) (r : ℕ) :=
  R.filter fun x => ∃ y ∈ P, Near periodic (loc y) (loc x) r

theorem mem_pad : x ∈ pad periodic loc R P r ↔ x ∈ R ∧ ∃ y ∈ P, Near periodic (loc y) (loc x) r :=
  Finset.mem_filter

theorem pad_self (periodic : Bool) (loc : S → Point μ L) (hp : P ⊆ R) (r : ℕ) :
    P ⊆ pad periodic loc R P r := fun x hx =>
  mem_pad.mpr ⟨hp hx,x,hx,by simp [Near,distAxis,cycleDist]⟩

theorem pad_sub : pad periodic loc R P r ⊆ R := Finset.filter_subset _ _

theorem pad_mono (h : P ⊆ M) (hr : r ≤ s) :
    pad periodic loc R P r ⊆ pad periodic loc R M s := by
  intro x hx
  obtain ⟨hx,y,hy,he⟩ := mem_pad.mp hx
  exact mem_pad.mpr ⟨hx,y,h hy,fun i => (he i).trans hr⟩

theorem pad_add (h : P ⊆ pad periodic loc R M s) (hr : s+r ≤ u) :
    pad periodic loc R P r ⊆ pad periodic loc R M u := by
  intro x hx
  obtain ⟨hx,y,hy,he⟩ := mem_pad.mp hx
  obtain ⟨_,z,hz,hf⟩ := mem_pad.mp (h hy)
  exact mem_pad.mpr ⟨hx,z,hz,hf.trans he hr⟩

end Barrier.Wide


