import Barrier.AccountSite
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


theorem rename (a : Register d X A₁) (b : Register d Y A₂) (he : X = Y)
    (e : A₂ ≃ A₁) (hr : ∀ x, e (b.read x) = a.read x) (ρ : Alg d) :
    marginal b ρ = (marginal a ρ).submatrix e e := by
  subst Y
  have hh : a.division (basic d Xᶜ) =
      (b.division (basic d Xᶜ)).trans (e.prodCongr (Equiv.refl _)) :=
    Equiv.ext fun x => Prod.ext (hr x).symm rfl
  unfold marginal group
  rw [hh]
  ext i j
  simp only [dropR,of_apply,submatrix_apply,Equiv.symm_trans_apply,
    Equiv.prodCongr_symm, Equiv.prodCongr_apply, Equiv.symm_apply_apply, Equiv.refl_symm,
    Equiv.refl_apply,Prod.map]

theorem second (a : Register d X A₁) (b : Register d Y A₂) (hd : Disjoint X Y) (ρ : Alg d) :
    dropL (marginal (both a b hd) ρ) = marginal b ρ := by
  have hh := rename (both a b hd) (both b a hd.symm) (Finset.union_comm X Y)
    (Equiv.prodComm _ _) (fun _ => rfl) ρ
  rw [← first b a hd.symm,hh]
  rfl

theorem combine_first (a : Register d X A₁) (b : Register d Y A₂) (c : Register d Z A₃)
    (h₁ : Disjoint X Y) (h₂ : Disjoint X Z) (h₃ : Disjoint Y Z) (ρ : Alg d) :
    leftTwo (marginal (both a (both b c h₃) (Finset.disjoint_union_right.mpr ⟨h₁,h₂⟩)) ρ) =
      marginal (both a b h₁) ρ := by
  have hd := Finset.disjoint_union_left.mpr ⟨h₂,h₃⟩
  have he := rename (both a (both b c h₃) (Finset.disjoint_union_right.mpr ⟨h₁,h₂⟩))
    (both (both a b h₁) c hd) (Finset.union_assoc _ _ _).symm
    (Equiv.prodAssoc _ _ _) (fun _ => rfl) ρ
  rw [← first (both a b h₁) c hd,he]
  rfl

def joint (a : Register d X A₁) (b : Register d Y A₂) (c : Register d Z A₃)
    (h₁ : Disjoint X Y) (h₂ : Disjoint X Z) (h₃ : Disjoint Y Z) (ρ : Alg d) :=
  marginal (both a (both b c h₃) (Finset.disjoint_union_right.mpr ⟨h₁,h₂⟩)) ρ

theorem joint_cmi (a : Register d X A₁) (b : Register d Y A₂) (c : Register d Z A₃)
    (h₁ : Disjoint X Y) (h₂ : Disjoint X Z) (h₃ : Disjoint Y Z) (hρ : State ρ) :
    cmi (joint a b c h₁ h₂ h₃ ρ) = entropy ρ (X ∪ Y) + entropy ρ (Y ∪ Z) -
      entropy ρ (X ∪ (Y ∪ Z)) - entropy ρ Y := by
  unfold cmi joint
  rw [combine_first a b c h₁ h₂ h₃,second,first]
  simp only [entropy_eq hρ]

end Barrier.Assembly


