import Barrier.Account
noncomputable section
open Matrix Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
open TwoD TwoD.B
namespace Barrier.Assembly
open Shell
set_option linter.unusedSectionVars false
variable {Ω I : Type} [DecidableEq Ω] [DecidableEq I] {U V : Finset I}
  {R S T A B X Y Z : Finset Ω}

variable {x p z : I → Finset Ω} {C : Finset Ω} {f : Profile Ω}


/-- X is a piece, P its 10w enlargement. T is the system and R its reference. -/
def liveLoss (f : Profile Ω) (R T X P : Finset Ω) :=
  f.loss X (P \ X) ((R ∪ T) \ X)

def keptLoss (f : Profile Ω) (R T P X Z Y : Finset Ω) :=
  f.loss X Y (Z ∪ ((R ∪ T) \ P))

def addedLoss (f : Profile Ω) (R T P Z Y : Finset Ω) :=
  f.loss Y P ((R ∪ T) ∪ (Z \ Y))

theorem kept (f : Profile Ω) (hx : ∀ i ∈ U, x i ⊆ p i)
    (ht : ∀ i ∈ U, p i ⊆ T) (hp : (U : Set I).PairwiseDisjoint p)
    (hr : Disjoint R T) (hz : Disjoint T (U.biUnion z)) :
    f.score R (U.biUnion x ∪ U.biUnion z) - f.score R (U.biUnion z) ≤
      ∑ i ∈ U, keptLoss f R T (p i) (x i) (U.biUnion z) (z i) := by
  apply f.batch U R _ x z (fun i => U.biUnion z ∪ ((R ∪ T) \ p i))
  · exact fun i hi => Finset.subset_biUnion_of_mem z hi
  · intro i hi j hj
    rcases Finset.mem_union.mp hj with h|h
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr
        ⟨Finset.mem_union_left _ h,fun hg => Finset.disjoint_left.mp hr h (ht i hi hg)⟩)
    · exact Finset.mem_union_left _ h
  · intro i hi j hj hn m hm
    have hb := hx j hj hm
    have hc := ht j hj hb
    have hd := Finset.disjoint_right.mp (hp hi hj hn) hb
    exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hc,hd⟩)
  · intro i hi
    rw [Finset.disjoint_left]
    intro j hj hg
    have hm := hx i hi hj
    rcases Finset.mem_union.mp hg with h|h
    · exact Finset.disjoint_left.mp hz (ht i hi hm) h
    · exact (Finset.mem_sdiff.mp h).2 hm

theorem added (f : Profile Ω) (ht : ∀ i ∈ U, p i ⊆ T)
    (hp : (U : Set I).PairwiseDisjoint z) (hz : Disjoint (R ∪ T) (U.biUnion z)) :
    f.score R (U.biUnion z ∪ T) - f.score R T ≤
      ∑ i ∈ U, addedLoss f R T (p i) (U.biUnion z) (z i) := by
  apply f.batch U R T z p (fun i => (R ∪ T) ∪ (U.biUnion z \ z i)) ht
  · exact fun i _ => Finset.subset_union_left
  · intro i hi j hj hn m hm
    exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr
      ⟨Finset.mem_biUnion.mpr ⟨j,hj,hm⟩,Finset.disjoint_right.mp (hp hi hj hn) hm⟩)
  · intro i hi
    rw [Finset.disjoint_left]
    intro j hj hg
    rcases Finset.mem_union.mp hg with h|h
    · exact Finset.disjoint_left.mp hz h (Finset.mem_biUnion.mpr ⟨i,hi,hj⟩)
    · exact (Finset.mem_sdiff.mp h).2 hj

end Barrier.Assembly


