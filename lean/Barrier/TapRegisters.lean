import Barrier.TapRead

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


namespace Assembly.Tap
open RingRecord

variable {X P R W T Z : Type} [Fintype X] [Fintype P] [Fintype R] [Fintype W] [Fintype T]
  [Fintype Z] [DecidableEq X] [DecidableEq P] [DecidableEq R] [DecidableEq W]
  [DecidableEq T] [DecidableEq Z]


open DoubleCut MeasureTheory



open Shell Shell.Register
variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] {d : Sites Ω} {U V Y : Finset Ω}

/-- Rename an entire register without changing its support. -/
def relabel (a : Register d U A) (e : A ≃ B) : Register d U B where
  read x := e (a.read x)
  onto := e.surjective.comp a.onto
  same x y := e.injective.eq_iff.trans (a.same x y)

def joinGap (h₁ : U ⊆ V) (h₂ : V ⊆ Y) (a : Register d (gap U V) A)
    (b : Register d (gap V Y) B) : Register d (gap U Y) (A × B) :=
  a.pair b (Finset.disjoint_left.mpr fun _ hi hj => (mem_gap.mp hj).2 (mem_gap.mp hi).1)
    (by
      intro i
      simp only [mem_gap]
      have : i ∈ U → i ∈ V := fun hi => h₁ hi
      have : i ∈ V → i ∈ Y := fun hi => h₂ hi
      tauto)

def omitBand (h₁ : U ⊆ V) (h₂ : V ⊆ Y) (a : Register d U A)
    (b : Register d (gap V Y) B) : Register d (Y \ gap U V) (A × B) :=
  a.pair b (Finset.disjoint_left.mpr fun _ hi hj => (mem_gap.mp hj).2 (h₁ hi))
    (by
      intro i
      simp only [mem_gap,Finset.mem_sdiff]
      have : i ∈ U → i ∈ V := fun hi => h₁ hi
      have : i ∈ V → i ∈ Y := fun hi => h₂ hi
      tauto)

def reorderIdle (A R W T : Type) : (A × R) × W × T ≃ Idle A R W T :=
  ⟨fun i => (i.2.2,i.1,i.2.1),fun i => (i.2.1,i.2.2,i.1),fun _ => rfl,fun _ => rfl⟩

def reorderRest (B C R S W T : Type) : (B × C) × R × S × W × T ≃
    RingRecord.Buffer (B × C) R S W T :=
  ⟨fun ⟨p,r,s,w,t⟩ => (((p,r),s),w,t),
    fun ⟨⟨⟨p,r⟩,s⟩,w,t⟩ => (p,r,s,w,t),fun _ => rfl,fun _ => rfl⟩

end Assembly.Tap
end Barrier


