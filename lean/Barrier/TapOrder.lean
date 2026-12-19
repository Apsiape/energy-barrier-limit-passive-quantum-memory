import Barrier.JoinWhole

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



def move (X P R S W T F Z B : Type) :
    (X × Z × F × B) × RingRecord.Buffer P R S W T ≃
      Z × Patch (X × P) R S W T × F × B :=
  ⟨fun i => (i.1.2.1,patchOf i.1.1 i.2,i.1.2.2),
    fun ⟨z,⟨⟨⟨⟨x,p⟩,r⟩,s⟩,w,t⟩,f,b⟩ => ((x,z,f,b),((p,r),s),w,t),
    fun _ => rfl,fun _ => rfl⟩

theorem trim_submatrix (ρ : Op E) (k : Z × Patch (X × P) R S W T × F × B ≃ E) :
    let l := (move X P R S W T F Z B).trans k
    dropR (ρ.submatrix l l) = trim (ρ.submatrix k k) := rfl

def liveOrder (e : Live (X × P) R S W T F ≃ E) :
    X × RingRecord.Buffer P R S W T × F ≃ E :=
  (show X × RingRecord.Buffer P R S W T × F ≃ Live (X × P) R S W T F from
    ⟨fun i => fromPatch (patchOf i.1 i.2.1) i.2.2,
     fun ⟨⟨x,p⟩,r,s,w,t,f⟩ => (x,(((p,r),s),w,t),f),fun _ => rfl,fun _ => rfl⟩).trans e

theorem live_submatrix (e : Live (X × P) R S W T F ≃ E) {ρ : Op E} (h : State ρ) (t : ℝ) :
    ρ.submatrix (liveOrder e) (liveOrder e) =
      RingRecord.live (vector (ρ.submatrix e e) t) := by
  ext ⟨a,p,f⟩ ⟨b,q,g⟩
  exact (live_entry (h.relabel e) t a b p q f g).symm

end Assembly.Tap
end Barrier


