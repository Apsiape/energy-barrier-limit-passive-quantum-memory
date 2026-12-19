import Barrier.GainBound

noncomputable section
open Matrix TwoD Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]

open Filter Topology SquareTrace
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

variable {m : ℕ}

def splitSite (X : Op (Fin (m+1) → A)) (i : Fin (m+1)) :=
  X.submatrix (Fin.insertNthEquiv (fun _ => A) i) (Fin.insertNthEquiv (fun _ => A) i)

def tailState (X : Op (Fin (m+1) → A)) := dropL (splitSite X 0)

theorem State.splitSite_state {X : Op (Fin (m+1) → A)} (h : State X) (i : Fin (m+1)) :
    State (splitSite X i) := h.relabel _

theorem State.tail_state {X : Op (Fin (m+1) → A)} (h : State X) :
    State (tailState X) := (h.splitSite_state 0).right

theorem insertRow (i : Fin (m+1)) (x : A × (Fin m → A)) :
    Fin.insertNthEquiv (fun _ => A) i x = @Fin.insertNth _ (fun _ => A) i x.1 x.2 := rfl

theorem consRow (x : A × (Fin m → A)) :
    Fin.consEquiv (fun _ => A) x = (Fin.cons x.1 x.2 : Fin (m+1) → A) := rfl

theorem splitSite_left (X : Op (Fin (m+1) → A)) (i : Fin (m+1)) :
    dropR (splitSite X i) = atSite X i := by
  ext a b
  rw [atSite,of_apply,← (Fin.insertNthEquiv (fun _ => A) i).sum_comp,Fintype.sum_prod_type]
  simp [splitSite,dropR,Finset.sum_ite_irrel,insertRow]

theorem tail_site (X : Op (Fin (m+1) → A)) (i : Fin m) :
    atSite (tailState X) i = atSite X i.succ := by
  ext a b
  rw [atSite,atSite,of_apply,of_apply]
  conv_rhs => rw [← (Fin.consEquiv (fun _ : Fin (m+1) => A)).sum_comp,Fintype.sum_prod_type,
    Finset.sum_comm]
  simp [tailState,dropL,splitSite,Finset.sum_ite_irrel,consRow,← Fin.cons_update]

theorem tail_joint (X : Op (Fin (m+2) → A)) (i : Fin (m+1)) :
    splitSite (tailState X) i =
      ends (localPerm (splitSite X i.succ) (Equiv.refl _) (Fin.consEquiv (fun _ => A))) := by
  ext a b
  simp [tailState,dropL,ends,localPerm,splitSite,consRow,insertRow]

theorem mi_relabel {X : Op (A × B)} (h : State X) (a : I ≃ A) (b : J ≃ B) :
    mi (localPerm X a b) = mi X := by
  rw [mi,mi,dropR_localPerm,dropL_localPerm,H_relabel h.left,H_relabel h.right,
    localPerm,H_relabel h]

theorem tail_info {X : Op (Fin (m+2) → A)} (h : State X) (i : Fin (m+1)) :
    mi (splitSite (tailState X) i) ≤ mi (splitSite X i.succ) := by
  rw [tail_joint]
  let a := Equiv.refl A
  let b := Fin.consEquiv (fun _ : Fin (m+1) => A)
  have hs := h.splitSite_state i.succ
  exact (mi_ends (hs.relabel (Equiv.prodCongr a b))).trans_eq (mi_relabel hs a b)

end Barrier


