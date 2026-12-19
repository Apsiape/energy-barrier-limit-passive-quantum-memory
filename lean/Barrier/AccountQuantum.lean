import Barrier.AccountReserve
noncomputable section
open Matrix Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
open TwoD TwoD.B
namespace Barrier.Assembly
open Shell
set_option linter.unusedSectionVars false
variable {Ω I : Type} [DecidableEq Ω] [DecidableEq I] {U V : Finset I}
  {R S T A B X Y Z : Finset Ω}

open Register
variable [Fintype Ω] {d : Sites Ω} {ρ : Alg d}
  {A₁ A₂ A₃ A₄ : Type} [Fintype A₁] [Fintype A₂] [Fintype A₃] [Fintype A₄]
  [DecidableEq A₁] [DecidableEq A₂] [DecidableEq A₃] [DecidableEq A₄]


/-- Assembly for a joint state of the reference, live system and recorded answers. -/
theorem quantum (hρ : State ρ)
    {x p z : I → Finset Ω}
    (hr : Disjoint R T) (hz : Disjoint (R ∪ T) (U.biUnion z))
    (hd : Disjoint (U.biUnion x) (V.biUnion x))
    (hu : ∀ i ∈ U, x i ⊆ p i) (hv : ∀ i ∈ V, x i ⊆ p i)
    (ht : ∀ i ∈ U, p i ⊆ T) (hs : ∀ i ∈ V, p i ⊆ T)
    (h₁ : (U : Set I).PairwiseDisjoint p) (h₂ : (V : Set I).PairwiseDisjoint p)
    (h₃ : (U : Set I).PairwiseDisjoint z) :
    let f := profile hρ
    let C := (T \ V.biUnion x) \ U.biUnion x
    f.loss T (U.biUnion z) (R ∪ U.biUnion z) ≤ 2*Real.log (Fintype.card (Piece d C)) +
      (∑ i ∈ U, (keptLoss f R T (p i) (x i) (U.biUnion z) (z i) +
        addedLoss f R T (p i) (U.biUnion z) (z i))) +
      ∑ i ∈ V, liveLoss f R T (x i) (p i) := by
  intro f C
  have ha : U.biUnion x ⊆ T :=
    Finset.biUnion_subset.mpr fun i hi => (hu i hi).trans (ht i hi)
  have hb : U.biUnion x ⊆ T \ V.biUnion x := fun _ hg =>
    Finset.mem_sdiff.mpr ⟨ha hg,Finset.disjoint_left.mp hd hg⟩
  exact combine f hr hz hu hv ht hs h₁ h₂ h₃
    (increment hρ (hr.mono_right Finset.sdiff_subset) hb)

end Barrier.Assembly


