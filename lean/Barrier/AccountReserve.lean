import Barrier.AccountSSA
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


theorem increment (hρ : State ρ) (hr : Disjoint R B) (ha : A ⊆ B) :
    (profile hρ).score R B - (profile hρ).score R A ≤
      2 * Real.log (Fintype.card (Piece d (B \ A))) := by
  have h₁ : Disjoint (B \ A) A := Finset.disjoint_left.mpr fun _ hi hj =>
    (Finset.mem_sdiff.mp hi).2 hj
  have h₂ : Disjoint (B \ A) R := hr.symm.mono_left Finset.sdiff_subset
  have h₃ : Disjoint A R := hr.symm.mono_left ha
  have hψ : State (joint (basic d (B \ A)) (basic d A) (basic d R) h₁ h₂ h₃ ρ) :=
    marginal_state hρ _
  have he := loss_joint hρ (basic d (B \ A)) (basic d A) (basic d R) h₁ h₂ h₃
  rw [Finset.union_comm A R,← Profile.diff,Finset.union_comm (B \ A),
    Finset.union_sdiff_of_subset ha] at he
  exact he.trans_le hψ.cmi_upper

end Barrier.Assembly


