import Barrier.CutMeter

noncomputable section
open Matrix TwoD Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]

open Filter Topology SquareTrace
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

variable {C D E F : Type} [Fintype C] [Fintype D] [Fintype E] [Fintype F]
  [DecidableEq C] [DecidableEq D] [DecidableEq E] [DecidableEq F]


namespace RingRecord

variable {X P R W T Z : Type} [Fintype X] [Fintype P] [Fintype R] [Fintype W] [Fintype T]
  [Fintype Z] [DecidableEq X] [DecidableEq P] [DecidableEq R] [DecidableEq W]
  [DecidableEq T] [DecidableEq Z]

/-- W is the third ring, T is the remaining live buffer, and F is the far exterior.
In the second copy the order is reversed. -/
abbrev Outside (W T F : Type) := (W × T × F) × (F × T) × W
abbrev Interior (A R S : Type) := (A × R) × S
abbrev Buffer (P R S W T : Type) := ((P × R) × S) × W × T
abbrev Doubled (A R S W T F : Type) := A × (R × A × R) × S × Outside W T F × S

/-- Forget the primed registers in cut two. -/
def liveCore (ρ : Op ((A × R × D) × S × (W × T × F) × E)) :
    Op ((A × R) × S × W × T × F) :=
  thinRight (thinLeft (localPerm ρ (Equiv.prodAssoc A R D) (Equiv.refl _)))

theorem liveCore_bound {ρ : Op ((A × R × D) × S × (W × T × F) × E)} (h : State ρ) :
    State (liveCore ρ) ∧ cmi (liveCore ρ) ≤ cmi ρ := by
  let Y := localPerm ρ (Equiv.prodAssoc A R D) (Equiv.refl _)
  have hy : State Y := h.relabel _
  have he : cmi Y = cmi ρ := cmi_relabel h _ (Equiv.refl S) (Equiv.refl _)
  exact ⟨hy.thinLeft.thinRight,
    ((cmi_thin_right hy.thinLeft).trans (cmi_thin_left hy)).trans_eq he⟩

/-- Move P,R from the left and W,T from the right to the conditioning system. -/
def liveCut (ρ : Op (((X × P) × R) × S × W × T × F)) :
    Op (X × Buffer P R S W T × F) :=
  moveRight (moveLeft (localPerm ρ
    ((Equiv.prodComm (P × R) X).trans (Equiv.prodAssoc X P R).symm)
    ((Equiv.refl S).prodCongr (Equiv.prodAssoc W T F))))

theorem liveCut_bound {ρ : Op (((X × P) × R) × S × W × T × F)} (h : State ρ) :
    cmi (liveCut ρ) ≤ cmi ρ := by
  let a := (Equiv.prodComm (P × R) X).trans (Equiv.prodAssoc X P R).symm
  let b := Equiv.prodAssoc W T F
  have ht : State (localPerm ρ a ((Equiv.refl S).prodCongr b)) := h.relabel _
  exact ((cmi_move_right ht.moveLeft).trans (cmi_move_left ht)).trans_eq (cmi_relabel h a _ b)

def exteriorEquiv (W T F : Type) : (F × F) × (W × T) × T × W ≃ Outside W T F :=
  ⟨fun i => ((i.2.1.1,i.2.1.2,i.1.1),(i.1.2,i.2.2.1),i.2.2.2),
    fun i => ((i.1.2.2,i.2.1.1),(i.1.1,i.1.2.1),i.2.1.2,i.2.2),fun _ => rfl,fun _ => rfl⟩

/-- Only the X and FF′ endpoints remain in the measured cut. -/
def residual (ρ : Op ((X × P) × Z × Outside W T F)) : Op (X × Z × F × F) :=
  thinRight (thinLeft (localPerm ρ (Equiv.refl _) ((Equiv.refl Z).prodCongr (exteriorEquiv W T F))))

theorem residual_bound {ρ : Op ((X × P) × Z × Outside W T F)} (h : State ρ) :
    cmi (residual ρ) ≤ cmi ρ := by
  let a := exteriorEquiv W T F
  have ht : State (localPerm ρ (Equiv.refl _) ((Equiv.refl Z).prodCongr a)) := h.relabel _
  exact ((cmi_thin_right ht.thinLeft).trans (cmi_thin_left ht)).trans_eq (cmi_relabel h _ _ a)

end RingRecord
end Barrier

