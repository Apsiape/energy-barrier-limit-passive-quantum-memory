import Barrier.TapExtra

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



def patchOf (x : X) (b : RingRecord.Buffer P R S W T) :
    Patch (X × P) R S W T := ((((x,b.1.1.1),b.1.1.2),b.1.2),b.2)

def trim (σ : Op (Z × Patch (X × P) R S W T × F × E)) : Op (X × Z × F × E) :=
  Matrix.of fun i j => ∑ b : RingRecord.Buffer P R S W T,
    σ (i.2.1,patchOf i.1 b,i.2.2) (j.2.1,patchOf j.1 b,j.2.2)

theorem keep_trim (σ : Op (Z × Patch (X × P) R S W T × F × E)) (Q : Table E B) :
    trim (Q.keep σ) = Q.keep (trim σ) := by
  ext ⟨a,z,f,i⟩ ⟨b,w,g,j⟩
  change (∑ u : RingRecord.Buffer P R S W T, if i = j then ∑ x, ∑ y, Q.effect i x y *
    σ (z,patchOf a u,f,y) (w,patchOf b u,g,x) else 0) = if i = j then ∑ x, ∑ y,
    Q.effect i x y * ∑ u : RingRecord.Buffer P R S W T,
      σ (z,patchOf a u,f,y) (w,patchOf b u,g,x) else 0
  split
  next he =>
    simp only [he,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.sum_comm]
  next _ => simp

end Assembly.Tap
end Barrier


