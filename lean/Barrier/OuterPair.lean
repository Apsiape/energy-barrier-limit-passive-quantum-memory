import Barrier.PairClose

noncomputable section
open Matrix TwoD Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]

variable {I J : Type} [Fintype I] [Fintype J] {θ : Op S}
  {P : A × A → Op S} {Q : B × B → Op S} {U : I → Op S} {V : J → Op S}

abbrev ReadPair (A B I J : Type) := (A × B) × (A × B) × I × J

def separated (P : A × A → Op S) (Q : B × B → Op S) (U : I → Op S) (V : J → Op S)
    (x : ReadPair A B I J) : Op S :=
  Q (x.1.2,x.2.1.2) * V x.2.2.2 * (U x.2.2.1 * P (x.1.1,x.2.1.1))

def adjacent (P : A × A → Op S) (Q : B × B → Op S) (U : I → Op S) (V : J → Op S)
    (x : ReadPair A B I J) : Op S :=
  U x.2.2.1 * (Q (x.1.2,x.2.1.2) * P (x.1.1,x.2.1.1) * V x.2.2.2)

theorem separated_state (h : State θ) (p : Stationary θ P) (q : Stationary θ Q)
    (u : Stationary θ U) (v : Stationary θ V) :
    State (recState θ (separated P Q U V)) := by
  let e : ReadPair A B I J ≃ ((A × A) × I) × J × B × B :=
    ⟨fun x => (((x.1.1,x.2.1.1),x.2.2.1),x.2.2.2,x.1.2,x.2.1.2),
     fun x => ((x.1.1.1,x.2.2.1),(x.1.1.2,x.2.2.2),x.1.2,x.2.1),
     fun _ => rfl,fun _ => rfl⟩
  exact rec_state h (((p.then_emit u).then_emit (v.then_emit q)).reindex e)

theorem adjacent_pair (u : Stationary θ U) (v : Stationary θ V)
    (P : A × A → Op S) (Q : B × B → Op S) :
    recState θ (adjacent P Q U V) = pairOut θ P Q := by
  ext a b
  rw [recState,of_apply,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  simp only [adjacent,u.after,v.before]
  rfl

theorem separated_cost (h : State θ) (p : Stationary θ P) (q : Stationary θ Q)
    (u : Stationary θ U) (v : Stationary θ V) :
    variation (recState θ (separated P Q U V)) (pairOut θ P Q) ≤
      swapCost θ (fun x : (A × A) × I => U x.2 * P x.1) V + swapCost θ U Q := by
  have hw : CFC.sqrt θ * (CFC.sqrt θ)ᴴ = θ := by
    rw [sqrt_adj,CFC.sqrt_mul_sqrt_self _ h.1.nonneg]
  have ha : State (recState θ (adjacent P Q U V)) := by
    rw [adjacent_pair u v]
    exact pair_state h p q
  rw [← adjacent_pair u v P Q]
  apply (variation_rec hw (separated_state h p q u v) ha).trans
  let Y (x : ReadPair A B I J) :=
    Q (x.1.2,x.2.1.2) * (U x.2.2.1 * P (x.1.1,x.2.1.1) * V x.2.2.2)
  apply (weight_triangle h _ Y _).trans
  apply le_of_eq
  congr 1
  · let e : (((A × A) × I) × J) × (B × B) ≃ ReadPair A B I J :=
      ⟨fun x => ((x.1.1.1.1,x.2.1),(x.1.1.1.2,x.2.2),x.1.1.2,x.1.2),
       fun x => ((((x.1.1,x.2.1.1),x.2.2.1),x.2.2.2),x.1.2,x.2.1.2),
       fun _ => rfl,fun _ => rfl⟩
    rw [weight,swapCost,weight,← Equiv.sum_comp e,Fintype.sum_prod_type]
    apply congrArg Real.sqrt
    refine Finset.sum_congr rfl fun x _ => ?_
    dsimp only [e,Equiv.coe_fn_mk,separated,Y]
    simp_rw [Matrix.mul_assoc (Q _),← Matrix.mul_sub,q.suffix_sum]
  · let e : (I × (B × B)) × (A × A) × J ≃ ReadPair A B I J :=
      ⟨fun x => ((x.2.1.1,x.1.2.1),(x.2.1.2,x.1.2.2),x.1.1,x.2.2),
       fun x => ((x.2.2.1,x.1.2,x.2.1.2),(x.1.1,x.2.1.1),x.2.2.2),
       fun _ => rfl,fun _ => rfl⟩
    rw [weight,swapCost,weight,← Equiv.sum_comp e,Fintype.sum_prod_type]
    apply congrArg Real.sqrt
    refine Finset.sum_congr rfl fun x _ => ?_
    dsimp only [e,Equiv.coe_fn_mk,adjacent,Y]
    rw [Fintype.sum_prod_type]
    simp only [← Matrix.mul_assoc,← Matrix.sub_mul,v.prefix_sum,p.prefix_sum]

end Barrier


