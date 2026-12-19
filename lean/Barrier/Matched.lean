import Barrier.OuterPair

noncomputable section
open Matrix TwoD Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]

variable {I J : Type} [Fintype I] [Fintype J] {θ : Op S}
  {P : A × A → Op S} {Q : B × B → Op S} {U : I → Op S} {V : J → Op S}

variable {n : ℕ}

def consPair (p : A × B) (x : Registers A B n) : Registers A B (n+1) :=
  (Fin.cons p.1 x.1, Fin.cons p.2 x.2)

def joinPair (A B : Type) (n : ℕ) :
    ((A × B) × Registers A B n) ≃ Registers A B (n+1) where
  toFun x := consPair x.1 x.2
  invFun x := ((x.1 0,x.2 0),Fin.tail x.1, Fin.tail x.2)
  left_inv x := by simp [consPair]
  right_inv x := by simp [consPair]

theorem sum_cons {R : Type} [AddCommMonoid R] (f : Registers A B (n+1) → R) :
    ∑ x, f x = ∑ p, ∑ x : Registers A B n, f (consPair p x) := by
  rw [← Equiv.sum_comp (joinPair A B n) f,Fintype.sum_prod_type]
  rfl

def trimPair (τ : Op (Registers A B (n+1))) : Op (Registers A B n) :=
  Matrix.of fun x y => ∑ p : A × B, τ (consPair p x) (consPair p y)

theorem matched_zero (τ : Op (Registers A B (n+1))) (p q : A × B) :
    matchedPair τ 0 p q = ∑ x : Registers A B n, τ (consPair p x) (consPair q x) := by
  rw [matchedPair,of_apply,sum_cons,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  simp only [consPair,Fin.cons_zero,Prod.mk.eta,Fin.update_cons_zero,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true]

theorem matched_succ (τ : Op (Registers A B (n+1))) (i : Fin n) :
    matchedPair τ i.succ = matchedPair (trimPair τ) i := by
  ext p q
  rw [matchedPair,of_apply,sum_cons,Finset.sum_comm]
  simp only [matchedPair,trimPair,of_apply,consPair,Fin.cons_succ,← Fin.cons_update,
    Finset.sum_ite_irrel,Finset.sum_const_zero]

def allPairs (θ : Op S) (P : A × A → Op S) (Q : B × B → Op S) (n : ℕ) :=
  pairOut θ (rowA P n) (rowB Q n)

theorem allPairs_entry (θ : Op S) (P : A × A → Op S) (Q : B × B → Op S) (p q : A × B)
    (x y : Registers A B n) :
    allPairs θ P Q (n+1) (consPair p x) (consPair q y) =
      ∑ r : A × B, ∑ z : Registers A B n,
        trace (Q (p.2,r.2) * rowB Q n (x.2,z.2) * (rowA P n (x.1,z.1) * P (p.1,r.1)) *
          θ * (Q (q.2,r.2) * rowB Q n (y.2,z.2) *
          (rowA P n (y.1,z.1) * P (q.1,r.1)))ᴴ) := by
  rw [allPairs,pairOut,recState,of_apply,sum_cons]
  simp only [pairK,rowA,rowB,consPair,splitRow,Equiv.coe_fn_mk,Fin.tail_cons,Fin.cons_zero]

theorem outer_marginal (θ : Op S) (P : A × A → Op S) (Q : B × B → Op S) (n : ℕ) :
    matchedPair (allPairs θ P Q (n+1)) 0 =
      recState θ (separated P Q (rowA P n) (rowB Q n)) := by
  ext p q
  rw [matched_zero]
  simp_rw [allPairs_entry]
  rw [Finset.sum_comm,recState,of_apply]
  conv_rhs => rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro r _
  let e : (Registers A B n × Registers A B n) ≃
      ((Row A n × Row A n) × Row B n × Row B n) :=
    ⟨fun x => ((x.1.1,x.2.1),x.1.2,x.2.2),fun x => ((x.1.1,x.2.1),x.1.2,x.2.2),
      fun _ => rfl,fun _ => rfl⟩
  conv_rhs => rw [← Equiv.sum_comp e,Fintype.sum_prod_type]
  rfl

theorem trim_allPairs (p : Stationary θ P) (q : Stationary θ Q) (n : ℕ) :
    trimPair (allPairs θ P Q (n+1)) = allPairs θ P Q n := by
  ext x y
  rw [trimPair,of_apply]
  simp_rw [allPairs_entry]
  conv_lhs =>
    arg 2; ext
    rw [Finset.sum_comm]
  rw [Finset.sum_comm,allPairs,pairOut,recState,of_apply]
  apply Finset.sum_congr rfl
  intro z _
  let e : ((A × A) × (B × B)) ≃ ((A × B) × (A × B)) :=
    ⟨fun x => ((x.1.1,x.2.1),x.1.2,x.2.2),fun x => ((x.1.1,x.2.1),x.1.2,x.2.2),
      fun _ => rfl,fun _ => rfl⟩
  rw [← Fintype.sum_prod_type',← Equiv.sum_comp e,Fintype.sum_prod_type]
  dsimp only [e,Equiv.coe_fn_mk]
  simp_rw [Matrix.mul_assoc (Q _) (rowB Q n _),q.after,← Matrix.mul_assoc (rowB Q n _),p.before]
  rfl

end Barrier


