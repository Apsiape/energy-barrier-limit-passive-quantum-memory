import Barrier.AccountLive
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


/-- Algebra of the assembly bound. The reserve is the complement of both families. -/
theorem combine (f : Profile Ω)
    (hr : Disjoint R T) (hz : Disjoint (R ∪ T) (U.biUnion z))
    (hu : ∀ i ∈ U, x i ⊆ p i) (hv : ∀ i ∈ V, x i ⊆ p i)
    (ht : ∀ i ∈ U, p i ⊆ T) (hs : ∀ i ∈ V, p i ⊆ T)
    (h₁ : (U : Set I).PairwiseDisjoint p) (h₂ : (V : Set I).PairwiseDisjoint p)
    (h₃ : (U : Set I).PairwiseDisjoint z)
    {M : ℝ} (hm : f.score R (T \ V.biUnion x) - f.score R (U.biUnion x) ≤ M) :
    f.loss T (U.biUnion z) (R ∪ U.biUnion z) ≤ M +
      (∑ i ∈ U, (keptLoss f R T (p i) (x i) (U.biUnion z) (z i) +
        addedLoss f R T (p i) (U.biUnion z) (z i))) +
      ∑ i ∈ V, liveLoss f R T (x i) (p i) := by
  have ht' : U.biUnion x ⊆ T :=
    Finset.biUnion_subset.mpr fun i hi => (hu i hi).trans (ht i hi)
  have ha := kept f hu ht h₁ hr (hz.mono_left Finset.subset_union_right)
  have hb := added f ht h₃ hz
  have hc := live f hr hv hs h₂
  have he : Disjoint R (U.biUnion x ∪ U.biUnion z) :=
    Finset.disjoint_union_right.mpr ⟨hr.mono_right ht',hz.mono_left Finset.subset_union_left⟩
  have hg := f.mono he (show U.biUnion x ⊆ _ from Finset.subset_union_left)
  rw [← f.diff,Finset.union_comm T,Finset.sum_add_distrib]
  linarith

end Barrier.Assembly


