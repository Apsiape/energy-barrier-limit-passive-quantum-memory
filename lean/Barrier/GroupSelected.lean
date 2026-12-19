import Barrier.OptAux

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

variable {M : Type} [Fintype M] [DecidableEq M]


def zipAMS (A M S : Type) (q : ℕ) :
    ((Fin q → A) × (Fin q → M)) × (Fin q → S) ≃ (Fin q → (A × M) × S) :=
  (Equiv.prodCongr (zipReg A M q) (Equiv.refl _)).trans (zipReg _ _ q)

def selected (τ : Op ((A × M) × S × B)) (q : ℕ) :=
  regroup (localPerm (copies (joinLeft τ) q) (zipAMS A M S q) (Equiv.refl _))

theorem State.selected_state {τ : Op ((A × M) × S × B)} (h : State τ) (q : ℕ) :
    State (selected τ q) :=
  ((h.joinLeft.copied q).relabel (Equiv.prodCongr (zipAMS A M S q) (Equiv.refl _))).relabel _

theorem selected_left (τ : Op ((A × M) × S × B)) (q : ℕ) :
    viewAM (selected τ q) = copies (viewAM τ) q := by
  ext a b
  let e := zipReg S B q
  have he := Fintype.prod_sum (fun i (s : S × B) =>
    τ ((a.1 i,a.2 i),s) ((b.1 i,b.2 i),s))
  rw [← e.sum_comp] at he
  exact he.symm

theorem selected_right (τ : Op ((A × M) × S × B)) (q : ℕ) :
    dropL (selected τ q) = copies (dropL τ) q := by
  ext a b
  let e := zipReg A M q
  have he := Fintype.prod_sum (fun i (am : A × M) =>
    τ (am,a.1 i,a.2 i) (am,b.1 i,b.2 i))
  rw [← e.sum_comp] at he
  exact he.symm

theorem selected_gap {τ : Op ((A × M) × S × B)} {ζ : Op (C × E)}
    (ht : State τ) (hz : State ζ) (q : ℕ) :
    EF (paired (joinLeft (selected τ q)) ζ) - EF (paired (dropL (selected τ q)) ζ) ≤
      q * fewError τ := by
  have he : EF (paired (joinLeft (selected τ q)) ζ) = EF (paired (copies (joinLeft τ) q) ζ) := by
    let a := Equiv.prodCongr (zipAMS A M S q) (Equiv.refl C)
    exact ((ht.joinLeft.copied q).paired_state hz).EF_relabel a (Equiv.refl _)
  rw [he,selected_right]
  exact (selected_factors ht hz q).2

theorem amsu_view {U : Type} [Fintype U] [DecidableEq U] (ψ : Op (A × M × S × U × B)) :
    viewAM (amsu ψ) = leftTwo ψ := by
  ext i j
  simp [viewAM,dropR,amsu,leftTwo,Fintype.sum_prod_type]

theorem State.amsu_state {U : Type} [Fintype U] [DecidableEq U] {ψ : Op (A × M × S × U × B)}
    (h : State ψ) : State (amsu ψ) := by
  let e : (((A × M) × S × U) × B) ≃ A × M × S × U × B :=
    ⟨fun i => (i.1.1.1,i.1.1.2,i.1.2.1,i.1.2.2,i.2),
      fun i => (((i.1,i.2.1),i.2.2.1,i.2.2.2.1),i.2.2.2.2),fun _ => rfl,fun _ => rfl⟩
  exact (h.relabel e).left

end Barrier


