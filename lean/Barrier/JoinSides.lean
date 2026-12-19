import Barrier.JoinLabel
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


open Register
namespace Joined
variable {S J : Type} [Fintype S] [DecidableEq S] [Fintype J] [DecidableEq J]
  {d : Sites S} {m : Sites J} {U V : Finset S} {W H₀ : Finset J}

theorem ld (J : Type) [Fintype J] [DecidableEq J] (h : Disjoint U V) :
    Disjoint (left J U) (left J V) := by
  rw [Finset.disjoint_left]
  rintro (x|x) hx hy
  · exact Finset.disjoint_left.mp h (left_mem.mp hx) (left_mem.mp hy)
  · exact left_out hx

theorem rd (S : Type) [Fintype S] [DecidableEq S] (h : Disjoint W H₀) :
    Disjoint (right S W) (right S H₀) := by
  rw [Finset.disjoint_left]
  rintro (x|x) hx hy
  · exact right_out hx
  · exact Finset.disjoint_left.mp h (right_mem.mp hx) (right_mem.mp hy)

theorem lr : Disjoint (left J U) (right S W) := by
  rw [Finset.disjoint_left]
  rintro (x|x) hx hy
  · exact right_out hy
  · exact left_out hx

theorem inside (J : Type) [Fintype J] [DecidableEq J] (h : U ⊆ V) :
    left J U ⊆ left J V := Finset.image_mono _ h

theorem sides (J : Type) [Fintype J] [DecidableEq J] (U : Finset S) :
    left J Uᶜ ∪ left J U = left J Finset.univ := by
  ext (x|x) <;> simp
  exact (em _).symm

theorem all (J S : Type) [Fintype S] [Fintype J] [DecidableEq S] [DecidableEq J] :
    left J (Finset.univ : Finset S) ∪ right S Finset.univ = Finset.univ := by
  ext (x|x) <;> simp

theorem gap_eq (J : Type) [Fintype J] [DecidableEq J] (U V : Finset S) :
    left J (gap U V) = left J V \ left J U := by
  ext (x|x) <;> simp [mem_gap]

def jointProfile {σ : Op (Config d × Config m)} (hσ : State σ) :=
  profile (hσ.relabel (split d m))


end Joined

end Barrier.Assembly


