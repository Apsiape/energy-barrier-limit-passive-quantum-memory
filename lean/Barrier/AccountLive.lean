import Barrier.Accounting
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


theorem live (f : Profile Ω) (hr : Disjoint R T) (hx : ∀ i ∈ V, x i ⊆ p i)
    (ht : ∀ i ∈ V, p i ⊆ T) (hp : (V : Set I).PairwiseDisjoint p) :
    f.score R T - f.score R (T \ V.biUnion x) ≤
      ∑ i ∈ V, liveLoss f R T (x i) (p i) := by
  have he : V.biUnion x ⊆ T := Finset.biUnion_subset.mpr fun i hi =>
    (hx i hi).trans (ht i hi)
  have hb : V.biUnion x ∪ (T \ V.biUnion x) = T := Finset.union_sdiff_of_subset he
  have hh := f.batch V R (T \ V.biUnion x) x (fun i => p i \ x i) (fun i => (R ∪ T) \ x i)
  rw [hb] at hh
  apply hh
  · intro i hi m hm
    obtain ⟨hm,hn⟩ := Finset.mem_sdiff.mp hm
    refine Finset.mem_sdiff.mpr ⟨ht i hi hm,?_⟩
    intro hc
    obtain ⟨j,hj,hg⟩ := Finset.mem_biUnion.mp hc
    by_cases hij : i = j
    · exact hn (hij.symm ▸ hg)
    · exact Finset.disjoint_left.mp (hp hi hj hij) hm (hx j hj hg)
  · intro i hi m hm
    rcases Finset.mem_union.mp hm with h|h
    · exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ h,
        fun hg => Finset.disjoint_left.mp hr h (he (Finset.mem_biUnion.mpr ⟨i,hi,hg⟩))⟩
    · obtain ⟨hm,hn⟩ := Finset.mem_sdiff.mp h
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hm,
        fun hg => hn (Finset.mem_biUnion.mpr ⟨i,hi,hg⟩)⟩
  · intro i hi j hj hn m hm
    have hg := hx j hj hm
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ (ht j hj hg),
      fun h => Finset.disjoint_right.mp (hp hi hj hn) hg (hx i hi h)⟩
  · exact fun i hi => Finset.disjoint_left.mpr fun _ hm hg => (Finset.mem_sdiff.mp hg).2 hm

end Barrier.Assembly


