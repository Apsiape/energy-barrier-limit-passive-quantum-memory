import Barrier.AccountDrop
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


def profile (hρ : State ρ) : Profile Ω where
  value := entropy ρ
  strong X Y Z hsub hd := by
    have h₁ := hd.mono_right hsub
    have h₂ := hd.mono_right (show Z \ Y ⊆ Z from Finset.sdiff_subset)
    have h₃ : Disjoint Y (Z \ Y) := Finset.disjoint_left.mpr fun i hi hj =>
      (Finset.mem_sdiff.mp hj).2 hi
    have ht : State (joint (basic d X) (basic d Y) (basic d (Z \ Y)) h₁ h₂ h₃ ρ) :=
      marginal_state hρ _
    have hb := ht.cmi_nonneg
    rw [joint_cmi _ _ _ _ _ _ hρ,Finset.union_sdiff_of_subset hsub] at hb
    linarith

theorem loss_joint (hρ : State ρ) (a : Register d X A₁)
    (b : Register d Y A₂) (c : Register d Z A₃)
    (h₁ : Disjoint X Y) (h₂ : Disjoint X Z) (h₃ : Disjoint Y Z) :
    (profile hρ).loss X Y (Y ∪ Z) = cmi (joint a b c h₁ h₂ h₃ ρ) := by
  rw [joint_cmi _ _ _ _ _ _ hρ]
  simp only [Profile.loss,Profile.changeAt,profile]
  ring

end Barrier.Assembly


