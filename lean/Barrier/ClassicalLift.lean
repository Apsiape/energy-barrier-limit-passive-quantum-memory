import Barrier.Separable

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


def classicalFirst (ρ : Op (S × B)) :=
  ∀ i j b d, i ≠ j → ρ (i,b) (j,d) = 0

theorem observed_classical (P : POVM E) (ρ : Op (A × B × E)) :
    classicalFirst (dropL (observe P ρ)) := by
  intro i j b d hij
  simp [dropL,observe,hij]

theorem lift_classical (F : Channel S C) {ρ : Op (S × B)} (h : classicalFirst ρ) :
    liftLeft F ρ = ∑ i, (F.act (columnState (1 : Op S) i)) ⊗ₖ block ρ i i := by
  ext i j
  rw [liftLeft_apply]
  have he (k : Fin F.count) (u : S) :
      (∑ v, F.K k i.1 v * ρ (v,i.2) (u,j.2)) = F.K k i.1 u * ρ (u,i.2) (u,j.2) := by
    rw [Finset.sum_eq_single u]
    · intro v _ hv
      rw [h _ _ _ _ hv,mul_zero]
    · simp
  simp [he,vecMulVec_apply,Channel.act,Matrix.mul_apply,Matrix.sum_apply,columnState,
    one_apply,ite_mul,mul_ite,apply_ite (starRingEnd ℂ),kroneckerMap_apply,block,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ => by ring

theorem trim_tensor (Y : Op (A × S)) (Z : Op B) :
    ends (regroup (Y ⊗ₖ Z)) = dropR Y ⊗ₖ Z := by
  ext i j
  simp [ends,regroup,dropR,kroneckerMap_apply,Finset.sum_mul]

theorem trim_sum (X : I → Op ((A × S) × B)) :
    ends (regroup (∑ i, X i)) = ∑ i, ends (regroup (X i)) := by
  ext a b
  simp only [ends,regroup,of_apply,submatrix_apply,Matrix.sum_apply]
  exact Finset.sum_comm

theorem sep_lift (F : Channel S (A × S)) {ρ : Op (S × B)} (h : State ρ) (hc : classicalFirst ρ) :
    ends (regroup (liftLeft F ρ)) ∈ separableStates A B := by
  let X (i : S) := block ρ i i
  let Y (i : S) := dropR (F.act (columnState (1 : Op S) i))
  have hy (i : S) : State (Y i) := by
    have hh : State (columnState (1 : Op S) i) :=
      ⟨column_positive _ _,by simp [columnState,trace,vecMulVec_apply,one_apply]⟩
    exact (hh.act F).left
  have hx (i) : (X i).PosSemidef := h.1.submatrix (Prod.mk i)
  have ht : ∑ i, X i = dropL ρ := by
    ext a b
    simp [X,block,dropL,Matrix.sum_apply]
  obtain ⟨p,φ,hφ,hp,_⟩ := normalize_list hx (ht.symm ▸ h.right)
  let e := (Fintype.equivFin S).symm
  rw [lift_classical F hc,trim_sum]
  simp_rw [trim_tensor]
  refine mem_convexHull_of_exists_fintype p.p (fun i => Y (e i) ⊗ₖ φ i)
    p.nonneg p.norm (fun i => ⟨(Y (e i),φ i),⟨hy _,hφ _⟩,rfl⟩) ?_
  apply Eq.trans _ (e.sum_comp (fun i => Y i ⊗ₖ X i))
  apply Finset.sum_congr rfl
  intro i _
  rw [← show p.p i • φ i = X (e i) from hp i]
  ext a b
  simp [kroneckerMap_apply,Complex.real_smul,mul_left_comm]

end Barrier

