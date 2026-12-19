import Barrier.Reshape

noncomputable section
open Matrix TwoD Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]


namespace DoubleCut
variable {C D : Type} [Fintype C] [Fintype D] [DecidableEq C] [DecidableEq D]

def cutEquiv (A S B : Type) :
    S × (A × A) × S × B × B ≃ (A × S × B) × A × S × B :=
  ⟨fun ⟨t,⟨a,p⟩,s,b,q⟩ => ((a,s,b),p,t,q),
   fun ⟨⟨a,s,b⟩,p,t,q⟩ => (t,(a,p),s,b,q),fun _ => rfl,fun _ => rfl⟩

def full (X : Op (A × S × B)) :=
  (doubled X).submatrix (cutEquiv A S B) (cutEquiv A S B)

def cut (X : Op (A × S × B)) := dropL (full X)

def otherEquiv (A S B : Type) :
    (S × A × A) × S × B × B ≃ S × (A × A) × S × B × B :=
  ⟨fun ⟨⟨t,p,a⟩,s,q,b⟩ => (t,(a,p),s,b,q),
   fun ⟨t,⟨a,p⟩,s,b,q⟩ => ((t,p,a),s,q,b),fun _ => rfl,fun _ => rfl⟩

def other (X : Op (A × S × B)) :=
  (full X).submatrix (otherEquiv A S B) (otherEquiv A S B)

variable {X : Op (A × S × B)}

theorem full_pure (h : hsSq X = 1) : Pure (full X) :=
  (doubled_pure (V := X) h).relabel _

theorem cut_state (h : hsSq X = 1) : State (cut X) :=
  (full_pure h).1.right

theorem arm_left (X : Op (A × S × B)) : leftTwo (cut X) = swap (arm X) := by
  ext i j
  simp only [leftTwo,dropR,cut,dropL,of_apply,submatrix_apply,swap,arm,Matrix.mul_apply,
    Fintype.sum_prod_type (α₁ := S) (α₂ := B × B)]
  rw [Finset.sum_comm]
  rfl

theorem other_left (X : Op (A × S × B)) : dropR (other X) = (arm Xᴴ)ᵀ := by
  ext i j
  simp [dropR,other,full,otherEquiv,cutEquiv,doubled,vectorize,vecMulVec_apply,arm,
    Matrix.mul_apply,reshape,mul_comm]

theorem other_right (X : Op (A × S × B)) :
    dropL (other X) = localPerm (dropL (cut X)) (Equiv.refl S) (Equiv.prodComm B B) := by
  ext i j
  simp only [dropL,other,cut,of_apply,localPerm,submatrix_apply,Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  rfl

theorem other_center (X : Op (A × S × B)) :
    dropR (dropR (other X)) = dropR (full X) := by
  ext i j
  simp only [dropR,other,of_apply,submatrix_apply,Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.sum_comm]
  rfl

/-- Purity expresses the doubled CMI as the sum of two conditional entropies.
Taking the adjoint interchanges the primed and live middle registers. -/
theorem cut_identity (h : hsSq X = 1) :
    cmi (cut X) = conditional (arm X) + conditional (arm Xᴴ) := by
  have hp := full_pure h
  have hq : Pure (other X) := hp.relabel _
  have hx := arm_state h
  have hy := arm_state ((adj_norm X).trans h)
  have hl : H (leftTwo (cut X)) = H (arm X) := by
    rw [arm_left]
    exact H_relabel hx _
  have hc : dropR (dropL (cut X)) = dropR (arm X) := by
    have hz : dropL (leftTwo (cut X)) = dropR (dropL (cut X)) := QIT.ptrL_margAB _
    rw [← hz,arm_left]
    rfl
  have hr := hq.equal_entropy
  rw [other_left,entropy_transpose hy,other_right,localPerm,H_relabel (cut_state h).right] at hr
  have hm : H (cut X) = H (dropR (arm Xᴴ)) := by
    have ht : dropR ((arm Xᴴ)ᵀ) = (dropR (arm Xᴴ))ᵀ := rfl
    unfold cut
    rw [← hp.equal_entropy,← other_center,other_left,ht,entropy_transpose hy.left]
  rw [cmi,hl,hc,← hr,hm,conditional,conditional]
  ring

end DoubleCut
end Barrier

