import Barrier.RowSymmetry

noncomputable section
open Matrix TwoD Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]

open Filter Topology SquareTrace
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

variable {m q k n N : ℕ}


def swapRest (I J : Type) : Option I ⊕ J ≃ Option J ⊕ I where
  toFun
    | .inl none => .inl none
    | .inl (some i) => .inr i
    | .inr j => .inl (some j)
  invFun
    | .inl none => .inl none
    | .inl (some j) => .inr j
    | .inr i => .inl (some i)
  left_inv x := by rcases x with (_|a)|b <;> rfl
  right_inv x := by rcases x with (_|a)|b <;> rfl

def pivot (i : Fin (m+1)) (j : Fin (n+1)) : Fin (m+1) ⊕ Fin n ≃ Fin (n+1) ⊕ Fin m :=
  (Equiv.sumCongr (finSuccEquiv' i) (Equiv.refl _)).trans
    ((swapRest _ _).trans (Equiv.sumCongr (finSuccEquiv' j).symm (Equiv.refl _)))

theorem pivot_center (i : Fin (m+1)) (j : Fin (n+1)) :
    pivot i j (.inl i) = .inl j := by simp [pivot,swapRest]

theorem pivot_first (i : Fin (m+1)) (j : Fin (n+1)) (k : Fin m) :
    pivot i j (.inl (i.succAbove k)) = .inr k := by simp [pivot,swapRest]

theorem pivot_second (i : Fin (m+1)) (j : Fin (n+1)) (k : Fin n) :
    pivot i j (.inr k) = .inl (j.succAbove k) := by simp [pivot,swapRest]

theorem assemble_pivot (e : Partition (n+1) m N) (i : Fin (m+1)) (j : Fin (n+1))
    (a : A) (x : Fin m → A) (y : Fin n → A) :
    assemble ((pivot i j).trans e) A (Fin.insertNthEquiv (fun _ => A) i (a,x),y) =
      assemble e A (Fin.insertNthEquiv (fun _ => A) j (a,y),x) := by
  funext k
  obtain ⟨k,rfl⟩ := ((pivot i j).trans e).surjective k
  cases k with
  | inl k =>
    rw [assemble_l,Equiv.trans_apply]
    cases k using Fin.succAboveCases i with
    | x => rw [pivot_center,assemble_l,insertRow,insertRow]; simp
    | p k => rw [pivot_first,assemble_r,insertRow]; simp
  | inr k =>
    rw [assemble_r,Equiv.trans_apply,pivot_second,assemble_l,insertRow]
    simp

def jointTail (X : Op ((Fin (n+1) → A) × (Fin m → A))) (j : Fin (n+1)) :=
  ends (regroup (localPerm X (Fin.insertNthEquiv (fun _ => A) j) (Equiv.refl _)))

theorem pivot_site (e : Partition (n+1) m N) (i : Fin (m+1)) (j : Fin (n+1))
    (X : Op (Fin N → A)) :
    splitSite (dropR (cutRows ((pivot i j).trans e) X)) i = jointTail (cutRows e X) j := by
  ext ⟨a,x⟩ ⟨b,y⟩
  simp only [splitSite,dropR,cutRows,submatrix_apply,of_apply,assemble_pivot]
  rfl

theorem joint_steer (X : Op ((Fin (n+1) → A) × (Fin m → A))) (j : Fin (n+1))
    (R : Op (Fin m → A)) : steer (jointTail X j) R = atSite (steer X R) j := by
  rw [← splitSite_left]
  ext a b
  simp only [steer,jointTail,ends,regroup,splitSite,dropR,of_apply,submatrix_apply,Finset.mul_sum]
  conv_lhs =>
    arg 2; ext
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  rfl

theorem joint_drop (X : Op ((Fin (n+1) → A) × (Fin m → A))) (j : Fin (n+1)) :
    dropR (jointTail X j) = atSite (dropR X) j := by
  rw [← splitSite_left]
  ext a b
  simp only [jointTail,ends,regroup,splitSite,dropR,of_apply,submatrix_apply]
  rw [Finset.sum_comm]
  rfl

end Barrier


