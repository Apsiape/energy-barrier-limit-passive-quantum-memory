import Barrier.MeterProduct
noncomputable section
open Matrix Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
open TwoD TwoD.B
namespace Barrier.Assembly
open Shell
set_option linter.unusedSectionVars false
variable {A B E F Y Z I : Type} [Fintype A] [Fintype B] [Fintype E] [Fintype F]
  [Fintype Y] [Fintype Z] [Fintype I] [DecidableEq A] [DecidableEq B] [DecidableEq E]
  [DecidableEq F] [DecidableEq Y] [DecidableEq Z] [DecidableEq I]


variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] {d : Sites Ω} {W P : I → Finset Ω}
open Register

namespace Batch
variable (Q : ∀ i, POVM (Piece d (W i)))
variable (hw : ∀ i, W i ⊆ P i) (hd : ∀ i j, i ≠ j → Disjoint (P i) (P j))

def idle (W : I → Finset Ω) := (Finset.univ.biUnion W)ᶜ

theorem idle_iff {x : Ω} : x ∈ idle W ↔ ∀ i, x ∉ W i := by
  simp [idle]

theorem same {A : Finset Ω} {u v : Config d} :
    restrictCfg A u = restrictCfg A v ↔ ∀ x ∈ A, u x = v x :=
  (basic d A).same u v

def all : Table (Config d) (Table.Words Q) :=
  Table.parallel Q (fun i => restrictCfg (W i)) (restrictCfg (idle W)) (by
    intro a b hi hg
    funext x
    by_cases hx : x ∈ idle W
    · exact same.mp hi x hx
    · obtain ⟨i,h⟩ := not_forall.mp (mt idle_iff.mpr hx)
      exact same.mp (hg i) x (not_not.mp h))

abbrev Others (i : I) := {j : I // j ≠ i}
abbrev rest (i : I) := Table.Words (fun j : Others i => Q j.val)

def split (i : I) : Table.Words Q ≃ Fin (Q i).count × rest Q i :=
  Equiv.piSplitAt i (fun j => Fin (Q j).count)

def outside (i : I) (hi : W i ⊆ P i) :
    Table (Piece d (P i)ᶜ) (rest Q i) :=
  Table.parallel (fun j : Others i => Q j.val)
    (fun j a => restrictCfg (W j.val) (extendCfg (P i)ᶜ a))
    (fun a => restrictCfg (idle W) (extendCfg (P i)ᶜ a)) (by
      intro a b he hg
      funext x
      have hx : x.val ∈ (P i)ᶜ := x.property
      suffices extendCfg (P i)ᶜ a x.val = extendCfg (P i)ᶜ b x.val by
        simpa [extendCfg,hx] using this
      by_cases h : x.val ∈ idle W
      · exact same.mp he _ h
      obtain ⟨j,hj⟩ := not_forall.mp (mt idle_iff.mpr h)
      have hj' := not_not.mp hj
      have hn : j ≠ i := by
        rintro rfl
        exact Finset.mem_compl.mp hx (hi hj')
      exact same.mp (hg ⟨j,hn⟩) _ hj')

end Batch

end Barrier.Assembly


