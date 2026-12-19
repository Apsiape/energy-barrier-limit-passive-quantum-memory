import Barrier.AccountTotal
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


def marginal (a : Register d X A₁) (ρ : Alg d) : Op A₁ :=
  dropR (a.group (basic d Xᶜ) ρ)

def entropy (ρ : Alg d) (X : Finset Ω) := H (marginal (basic d X) ρ)

theorem marginal_state (hρ : State ρ) (a : Register d X A₁) : State (marginal a ρ) :=
  (Register.state _ _ hρ).left

theorem outside_eq (a : Register d X A₁) (b : Register d Xᶜ A₂) (ρ : Alg d) :
    dropR (a.group b ρ) = marginal a ρ := by
  have he : a.division b = (a.division (basic d Xᶜ)).trans
      ((Equiv.refl A₁).prodCongr b.naming) := by
    ext x
    · rfl
    · exact (b.naming_read x).symm
  unfold marginal group
  rw [he]
  ext i j
  exact Fintype.sum_equiv b.naming.symm _ _ fun _ => rfl

theorem entropy_eq (hρ : State ρ) (a : Register d X A₁) :
    H (marginal a ρ) = entropy ρ X := by
  have he : a.division (basic d Xᶜ) = ((basic d X).division (basic d Xᶜ)).trans
      (a.naming.prodCongr (Equiv.refl _)) := by
    apply Equiv.ext
    intro x
    exact Prod.ext (a.naming_read x).symm rfl
  unfold entropy
  rw [← H_relabel (marginal_state hρ (basic d X)) a.naming.symm]
  unfold marginal group
  rw [he]
  rfl

def both (a : Register d X A₁) (b : Register d Y A₂) (hd : Disjoint X Y) :
    Register d (X ∪ Y) (A₁ × A₂) := a.pair b hd (fun _ => Finset.mem_union)

theorem first (a : Register d X A₁) (b : Register d Y A₂) (hd : Disjoint X Y) (ρ : Alg d) :
    dropR (marginal (both a b hd) ρ) = marginal a ρ := by
  let c := basic d (X ∪ Y)ᶜ
  have hf : Disjoint Y (X ∪ Y)ᶜ := Finset.disjoint_left.mpr fun i hi hj =>
    Finset.mem_compl.mp hj (Finset.mem_union_right _ hi)
  let e : Register d Xᶜ (A₂ × Piece d (X ∪ Y)ᶜ) := b.pair c hf (by
    intro i
    simp only [Finset.mem_compl,Finset.mem_union]
    have : i ∈ Y → i ∉ X := fun hi => Finset.disjoint_right.mp hd hi
    tauto)
  have he : a.division e = ((both a b hd).division c).trans (Equiv.prodAssoc _ _ _) :=
    Equiv.ext fun _ => rfl
  rw [← outside_eq a e]
  unfold marginal group
  rw [he]
  ext i j
  simp only [dropR,of_apply,Fintype.sum_prod_type]
  rfl

end Barrier.Assembly


