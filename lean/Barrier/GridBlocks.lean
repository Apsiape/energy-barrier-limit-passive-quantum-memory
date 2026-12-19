import Barrier.GridPartition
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

/-- We index by nonempty sets of positions, even if some have no active spins. -/
abbrev Block (G : Layout μ L h w) :=
  {a : Bool × Set (Point μ L) // a.2 ∈ G.family a.1 ∧ a.2.Nonempty}

def side (a : G.Block) := a.val.1
def area (a : G.Block) := a.val.2

theorem belongs (a : G.Block) : area a ∈ G.family (side a) := a.property.1

theorem valid (a : G.Block) : PieceShape μ L w (2+h) (area a) :=
  G.shape (belongs a) a.property.2

theorem match_at {a b : G.Block} (ha : p ∈ area a) (hb : p ∈ area b) : a = b := by
  have he := G.unique (belongs a) (belongs b) ha hb
  exact Subtype.ext (Prod.ext he.1 he.2)

theorem match_close {a b : G.Block} (he : side a = side b)
    (ha : p ∈ area a) (hb : q ∈ area b) (hc : Close (20*w) p q) : a = b := by
  have hf : area b ∈ G.family (side a) := he.symm ▸ belongs b
  exact Subtype.ext (Prod.ext he (G.apart (belongs a) hf ha hb hc))

theorem count_blocks (G : Layout μ L h w) : Fintype.card G.Block ≤ L^μ.D := by
  choose f hf using fun a : G.Block => a.property.2
  have hi : Function.Injective f := by
    intro a b he
    apply match_at (p := f a) (hf a)
    rw [he]
    exact hf b
  simpa [Point,Fintype.card_fun] using Fintype.card_le_of_injective f hi

def body (loc : S → Point μ L) (R : Finset S) (a : G.Block) :=
  occupied loc R (area a)

def buffer (periodic : Bool) (loc : S → Point μ L) (R : Finset S)
    (a : G.Block) := zone periodic loc R (body loc R a) w 10

def rest (G : Layout μ L h w) (loc : S → Point μ L) (R : Finset S) :=
  occupied loc R (remainder G.family)

theorem cover (G : Layout μ L h w) (hz : z ∈ R) :
    z ∈ rest G loc R ∨ ∃ a : G.Block, z ∈ body loc R a := by
  by_cases hr : loc z ∈ remainder G.family
  · exact .inl (Finset.mem_filter.mpr ⟨hz,hr⟩)
  · obtain ⟨c,V,hv,hp⟩ := not_not.mp hr
    exact .inr ⟨⟨(c,V),hv,loc z,hp⟩,Finset.mem_filter.mpr ⟨hz,hp⟩⟩

theorem rest_disjoint (loc : S → Point μ L) (R : Finset S) (a : G.Block) :
    Disjoint (rest G loc R) (body loc R a) := by
  intro U hu hv z hz
  obtain ⟨_,he⟩ := Finset.mem_filter.mp (hu hz)
  exact False.elim (he ⟨_,_,belongs a,(Finset.mem_filter.mp (hv hz)).2⟩)

end Layout

end Barrier.Grid


