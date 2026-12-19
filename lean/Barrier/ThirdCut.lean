import Barrier.RingCuts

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


abbrev Third (A R S W T F : Type) :=
  ((Interior A R S × S) × A × R) × W × (T × F) × F × T

def thirdEquiv (A R S W T F : Type) : W × Third A R S W T F ≃ Doubled A R S W T F :=
  ⟨fun ⟨w',⟨⟨⟨⟨a,r⟩,s⟩,s'⟩,a',r'⟩,w,⟨t,f⟩,f',t'⟩ =>
     (a,(r,a',r'),s,((w,t,f),(f',t'),w'),s'),
   fun ⟨a,⟨r,a',r'⟩,s,⟨⟨w,t,f⟩,⟨f',t'⟩,w'⟩,s'⟩ =>
     (w',((((a,r),s),s'),a',r'),w,(t,f),f',t'),fun _ => rfl,fun _ => rfl⟩

/-- In cut three the third primed ring is absent. -/
def thirdCut (ψ : Op (Doubled A R S W T F)) : Op (Third A R S W T F) :=
  dropL (ψ.submatrix (thirdEquiv A R S W T F) (thirdEquiv A R S W T F))

theorem thirdCut_state {ψ : Op (Doubled A R S W T F)} (h : State ψ) :
    State (thirdCut ψ) := (h.relabel _).right

def farEquiv (T F : Type) : T × (F × F) × T ≃ (T × F) × F × T :=
  ⟨fun i => ((i.1,i.2.1.1),i.2.1.2,i.2.2),fun i => (i.1.1,(i.1.2,i.2.1),i.2.2),
    fun _ => rfl,fun _ => rfl⟩

/-- Keep S′, condition on the whole live interior and restrict to FF′. -/
def beforeRecord (ρ : Op (Third A R S W T F)) :
    Op (S × (Interior A R S × W × T) × F × F) :=
  moveLeft (thinRight (moveRight (localPerm (thinLeft ρ)
    (Equiv.refl _) ((Equiv.refl W).prodCongr (farEquiv T F)))))

theorem beforeRecord_bound {ρ : Op (Third A R S W T F)} (h : State ρ) :
    State (beforeRecord ρ) ∧ cmi (beforeRecord ρ) ≤ cmi ρ := by
  let a := farEquiv T F
  have ht : State (localPerm (thinLeft ρ) (Equiv.refl _) ((Equiv.refl W).prodCongr a)) :=
    h.thinLeft.relabel _
  refine ⟨ht.moveRight.thinRight.moveLeft,?_⟩
  exact (((cmi_move_left ht.moveRight.thinRight).trans (cmi_thin_right ht.moveRight)).trans
    (cmi_move_right ht)).trans ((cmi_relabel h.thinLeft _ _ a).le.trans (cmi_thin_left h))

def revealed (Q : POVM S) (ρ : Op (Third A R S W T F)) :
    Op (Fin Q.count × (Interior A R S × W × T) × F × F) :=
  flipCut (answered Q (flipCut (beforeRecord ρ)))

theorem revealed_bound (Q : POVM S) {ρ : Op (Third A R S W T F)} (h : State ρ) :
    cmi (revealed Q ρ) ≤ cmi ρ := by
  obtain ⟨hs,he⟩ := beforeRecord_bound h
  rw [revealed,cmi_flip (hs.flipCut.answered Q)]
  exact (cmi_answered Q hs.flipCut).trans ((cmi_flip hs).le.trans he)

end RingRecord
end Barrier

