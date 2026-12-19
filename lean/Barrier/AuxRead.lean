import Barrier.ClassicalBound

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


abbrev Joint (A M S C B E : Type) := (((A × M) × S) × C) × B × E

def liftAux (A M S C B E : Type) : ((A × (S × C) × B × E) × M) ≃ Joint A M S C B E :=
  ⟨fun x => ((((x.1.1,x.2),x.1.2.1.1),x.1.2.1.2),x.1.2.2),
    fun x => ((x.1.1.1.1,(x.1.1.2,x.1.2),x.2),x.1.1.1.2),fun _ => rfl,fun _ => rfl⟩

def auxRead (X : Op (Joint A M S C B E)) (R : Op M) :=
  steer (X.submatrix (liftAux A M S C B E) (liftAux A M S C B E)) R

def keepAU (X : Op (Joint A M S C B E)) : Op ((A × B) × E) :=
  joinLeft (ends (dropR (X.submatrix (liftAux A M S C B E) (liftAux A M S C B E))))

def viewAM (τ : Op ((A × M) × S × B)) := dropR τ

theorem ends_sum (X : I → Op (A × S × B)) :
    ends (∑ i, X i) = ∑ i, ends (X i) := by
  ext a b
  simp only [ends,Matrix.sum_apply,of_apply]
  exact Finset.sum_comm

theorem aux_forget (X : Op (Joint A M S C B E)) (Q : POVM M) :
    ∑ a, joinLeft (ends (auxRead X (Q.effect a))) = keepAU X := by
  unfold keepAU auxRead
  rw [← steer_sum _ Q,ends_sum]
  ext i j
  simp [joinLeft,Matrix.sum_apply]

theorem aux_positive {X : Op (Joint A M S C B E)} (h : X.PosSemidef)
    (Q : POVM M) (a : Fin Q.count) :
    (auxRead X (Q.effect a)).PosSemidef := steer_positive (h.submatrix _) Q a

theorem ends_positive {X : Op (A × S × B)} (h : X.PosSemidef) : (ends X).PosSemidef :=
  QIT.ptrR_posSemidef ((h.submatrix (permuteFirst S A B)).submatrix (Equiv.prodComm _ _))

theorem dropL_ends (X : Op (A × S × B)) : dropL (ends X) = dropL (dropL X) := by
  ext i j
  simp only [dropL,ends,of_apply]
  exact Finset.sum_comm

theorem keepAU_right (X : Op (Joint A M S C B E)) :
    dropL (regroup (keepAU X)) = dropL X := by
  ext i j
  simp only [dropL,regroup,keepAU,joinLeft,ends,dropR,submatrix_apply,of_apply,liftAux,
    Equiv.coe_fn_mk,Equiv.prodAssoc_symm_apply,Equiv.prodAssoc_apply,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  conv_lhs =>
    arg 2; ext
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]

theorem aux_read_sum (X : I → Op (Joint A M S C B E)) (R : Op M) :
    auxRead (∑ i, X i) R = ∑ i, auxRead (X i) R := by
  unfold auxRead
  rw [← steer_add_list]
  congr 1
  ext i j
  simp [Matrix.sum_apply]

theorem aux_residual (τ : Op ((A × M) × S × B)) (ζ : Op (C × E)) (Q : POVM M) :
    ∑ a, dropL (auxRead (paired (joinLeft τ) ζ) (Q.effect a)) = paired (dropL τ) ζ := by
  unfold auxRead
  rw [← dropL_sum,steer_sum]
  ext i j
  simp [dropL,dropR,paired,liftAux,joinLeft,Fintype.sum_prod_type,Finset.sum_mul]

theorem aux_left (τ : Op ((A × M) × S × B)) {ζ : Op (C × E)} (h : State ζ) (R : Op M) :
    dropR (dropR (joinLeft (ends (auxRead (paired (joinLeft τ) ζ) R)))) =
      steer (viewAM τ) R := by
  ext i j
  let g (b : B) (s : S) (u v : M) := R u v * τ ((i,v),s,b) ((j,u),s,b)
  have hh : ∑ e, ∑ c, ζ (c,e) (c,e) = 1 := by
    rw [Finset.sum_comm,← Fintype.sum_prod_type (fun p : C × E => ζ p p)]
    exact h.2
  simp only [dropR,joinLeft,ends,auxRead,paired,steer,submatrix_apply,of_apply,
    liftAux,Equiv.coe_fn_mk,Equiv.prodAssoc_apply,Equiv.prodProdProdComm_apply,
    kroneckerMap_apply,Fintype.sum_prod_type,viewAM,← mul_assoc]
  simp only [← Finset.sum_mul,← Finset.mul_sum,hh,mul_one]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  change (∑ s, ∑ b, ∑ u, ∑ v, g b s u v) = ∑ u, ∑ v, ∑ s, ∑ b, g b s u v
  have rotate {U V W : Type} [Fintype U] [Fintype V] [Fintype W] (f : U → V → W → ℂ) :
      (∑ a, ∑ b, ∑ c, f a b c) = ∑ c, ∑ a, ∑ b, f a b c := by
    conv_lhs =>
      arg 2; ext
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  rw [rotate (fun s b u => ∑ v, g b s u v)]
  exact Finset.sum_congr rfl fun u _ => rotate (fun s b v => g b s u v)

end Barrier


