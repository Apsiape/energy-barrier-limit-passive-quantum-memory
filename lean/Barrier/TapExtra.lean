import Barrier.MeterFactor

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



abbrev Patch (A R S W T : Type) := Interior A R S × W × T
abbrev Idle (A R W T : Type) := T × (A × R) × W

def fromPatch (h : Patch A R S W T) (f : F) : Live A R S W T F :=
  (h.1.1.1,h.1.1.2,h.1.2,h.2.1,h.2.2,f)

def fromPrime (u : Idle A R W T) (s : S) (f : F) : Live A R S W T F :=
  (u.2.1.1,u.2.1.2,s,u.2.2,u.1,f)

def point (h : Patch A R S W T) (f : F) (u : Idle A R W T) (s : S) (g : F) :
    Doubled A R S W T F :=
  (h.1.1.1,(h.1.1.2,u.2.1),h.1.2,((h.2.1,h.2.2,f),(g,u.1),u.2.2),s)

theorem before_entry (ψ : Op (Doubled A R S W T F)) (a b : Patch A R S W T)
    (s r : S) (f g i j : F) :
    beforeRecord (thirdCut ψ) (s,a,f,i) (r,b,g,j) =
      ∑ u : Idle A R W T, ψ (point a f u s i) (point b g u r j) := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro t _
  rw [Fintype.sum_prod_type]
  rfl

theorem extra_entry (ψ : Op (Doubled (X × P) R S W T F)) (Q : POVM S)
    (a b : Patch (X × P) R S W T) (z z' : Fin Q.count) (f g i j : F) :
    extra Q ψ (z,a,f,i) (z',b,g,j) =
      if z = z' then ∑ s, ∑ r, Q.effect z s r *
        ∑ u : Idle (X × P) R W T, ψ (point a f u r i) (point b g u s j) else 0 := by
  simp only [← before_entry]
  rfl

end Assembly.Tap
end Barrier


