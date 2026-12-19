import Barrier.DoubleInfo

noncomputable section
open Matrix TwoD Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]


namespace DoubleCut
variable {C D : Type} [Fintype C] [Fintype D] [DecidableEq C] [DecidableEq D]

def col (Y : Op (A × S)) : Matrix (S × A × A) S ℂ :=
  Matrix.of fun i j => Y (i.2.1,i.1) (i.2.2,j)

def row (Z : Op (S × B)) : Matrix S (S × B × B) ℂ :=
  Matrix.of fun i j => Z (i,j.2.1) (j.1,j.2.2)

theorem col_gram (Y : Op (A × S)) : (col Y)ᴴ * col Y = dropL (Yᴴ * Y) := by
  ext i j
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,conjTranspose_apply,dropL,of_apply,col]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]

theorem col_middle (Y : Op (A × S)) : dropR (col Y * (col Y)ᴴ) = dropL (Y * Yᴴ) := by
  ext i j
  simp [Matrix.mul_apply,Fintype.sum_prod_type,dropR,dropL,col]

theorem row_gram (Z : Op (S × B)) : row Z * (row Z)ᴴ = dropR (Z * Zᴴ) := by
  ext i j
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,conjTranspose_apply,dropR,of_apply,row]
  rw [Finset.sum_comm]

theorem reshape_product (Y : Op (A × S)) (T : Op S) (Z : Op (S × B)) :
    reshape (onAS B Y * onS A B T * onSB A Z) = col Y * T * row Z := by
  ext i j
  let e := (Equiv.prodAssoc A S B).symm
  change ((Y ⊗ₖ (1 : Op B)).submatrix e e *
    (((1 : Op A) ⊗ₖ T) ⊗ₖ (1 : Op B)).submatrix e e * ((1 : Op A) ⊗ₖ Z))
    (i.2.1,i.1,j.2.1) (i.2.2,j.1,j.2.2) = _
  simp [Matrix.mul_apply,Fintype.sum_prod_type,one_apply,mul_ite,ite_mul,e,col,row]

theorem arm_product (Y : Op (A × S)) (T : Op S) (Z : Op (S × B))
    (h : T * dropR (Z * Zᴴ) * Tᴴ = 1) :
    arm (onAS B Y * onS A B T * onSB A Z) = col Y * (col Y)ᴴ := by
  rw [arm,reshape_product,conjTranspose_mul,conjTranspose_mul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (row Z),row_gram,← Matrix.mul_assoc (dropR _),
    ← Matrix.mul_assoc T,← Matrix.mul_assoc T,h,Matrix.one_mul]

theorem backward_zero {ρ : Op (A × S × B)} (h : State ρ) (hp : ρ.PosDef) (t : ℝ) :
    conditional (arm (backwardOrder ρ t)) = 0 := by
  obtain ⟨ha,hb,hs⟩ := h.full_marginals hp
  let Y := mpow (leftTwo ρ) (edgePoint t)
  have he : arm (backwardOrder ρ t) = col Y * (col Y)ᴴ :=
    arm_product _ _ _ (by rw [mpow_gram' hb,mpow_cancel hs])
  have hf : (col Y)ᴴ * col Y = dropR (dropL ρ) := by
    rw [col_gram,mpow_gram ha]
    exact QIT.ptrL_margAB _
  have hg : dropR (col Y * (col Y)ᴴ) = dropR (dropL ρ) := by
    rw [col_middle,mpow_gram' ha]
    exact QIT.ptrL_margAB _
  have hn : overlap (col Y) (col Y) = 1 := by
    rw [overlap,hf,h.right.left.2,Complex.one_re]
  have hu := (doubled_pure hn).equal_entropy
  rw [doubled_live,doubled_primed,hf,entropy_transpose h.right.left] at hu
  rw [conditional,he,hg,hu,sub_self]

end DoubleCut
end Barrier

