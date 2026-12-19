import Barrier.SwapCost
import Barrier.Lists

noncomputable section
open Matrix TwoD Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]

variable {I J : Type} [Fintype I] [Fintype J] {θ : Op S}

abbrev Row (A : Type) (n : ℕ) := Fin n → A

def splitRow (A : Type) (n : ℕ) :
    (Row A (n+1) × Row A (n+1)) ≃ (A × A) × Row A n × Row A n where
  toFun x := ((x.1 0,x.2 0),Fin.tail x.1, Fin.tail x.2)
  invFun x := (Fin.cons x.1.1 x.2.1, Fin.cons x.1.2 x.2.2)
  left_inv x := by simp
  right_inv x := by simp

/-- The first matched position is the outer pair of the emission circuit.
The other positions form the same circuit one size smaller. -/
def rowA (P : A × A → Op S) : (n : ℕ) → Row A n × Row A n → Op S :=
  Nat.rec (motive := fun n => Row A n × Row A n → Op S) (fun _ => 1)
    (fun n prev x => prev (splitRow A n x).2 * P (splitRow A n x).1)

def rowB (Q : B × B → Op S) : (n : ℕ) → Row B n × Row B n → Op S :=
  Nat.rec (motive := fun n => Row B n × Row B n → Op S) (fun _ => 1)
    (fun n prev x => Q (splitRow B n x).1 * prev (splitRow B n x).2)

theorem stationary_empty (A : Type) [Fintype A] (θ : Op S) :
    Stationary θ (fun _ : Row A 0 × Row A 0 => (1 : Op S)) := by
  constructor <;> simp [Row]

variable {P : A × A → Op S} {Q : B × B → Op S}

theorem Stationary.rowsA (p : Stationary θ P) (n : ℕ) :
    Stationary θ (rowA P n) := by
  induction n with
  | zero => exact stationary_empty A θ
  | succ n ih => exact (p.then_emit ih).reindex (splitRow A n)

theorem Stationary.rowsB (q : Stationary θ Q) (n : ℕ) :
    Stationary θ (rowB Q n) := by
  induction n with
  | zero => exact stationary_empty B θ
  | succ n ih => exact (ih.then_emit q).reindex ((splitRow B n).trans (Equiv.prodComm _ _))

theorem swapCost_rowsA (h : State θ) (p : Stationary θ P) (R : I → Op S) (n : ℕ) :
    swapCost θ (rowA P n) R ≤ n * swapCost θ P R := by
  induction n with
  | zero => simp [swapCost,weight,weightSq,rowA]
  | succ n ih =>
    have hs := swapCost_comp h p (p.rowsA n) R
    rw [← swapCost_reindex _ _ _ (splitRow A n)] at hs
    apply hs.trans
    push_cast
    linarith

theorem swapCost_rowsB (h : State θ) (q : Stationary θ Q) (R : I → Op S) (n : ℕ) :
    swapCost θ (rowB Q n) R ≤ n * swapCost θ Q R := by
  induction n with
  | zero => simp [swapCost,weight,weightSq,rowB]
  | succ n ih =>
    have hs := swapCost_comp h (q.rowsB n) q R
    rw [← swapCost_reindex _ _ _ ((splitRow B n).trans (Equiv.prodComm _ _))] at hs
    apply hs.trans
    push_cast
    linarith

theorem swapCost_rows (h : State θ) (p : Stationary θ P) (q : Stationary θ Q) (m n : ℕ) :
    swapCost θ (rowA P m) (rowB Q n) ≤ (m:ℝ) * n * swapCost θ P Q := by
  apply (swapCost_rowsA h p _ _).trans
  rw [swapCost_symm θ P Q,swapCost_symm θ P (rowB Q n),mul_assoc]
  exact mul_le_mul_of_nonneg_left (swapCost_rowsB h q P n) (by positivity)

end Barrier


