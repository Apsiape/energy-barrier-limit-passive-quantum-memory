import Barrier.Emission

noncomputable section
open Matrix TwoD Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]

def sectionAB (X : Op (A × S × B)) (i : A × A) (j : B × B) : Op S :=
  Matrix.of fun s t => X (i.1,s,j.1) (i.2,t,j.2)

theorem section_AS (X : Op (A × S)) (Y : Op (S × B)) (i : A × A) (j : B × B) :
    sectionAB (onAS B X * onSB A Y) i j = slice X i * sliceR Y j := by
  ext s t
  change ((X ⊗ₖ (1 : Op B)).submatrix (Equiv.prodAssoc A S B).symm
    (Equiv.prodAssoc A S B).symm * ((1 : Op A) ⊗ₖ Y)) (i.1,s,j.1) (i.2,t,j.2) = _
  simp [slice,sliceR,Matrix.mul_apply,Fintype.sum_prod_type,
    Matrix.one_apply,ite_mul,mul_ite]

theorem section_SB (X : Op (A × S)) (Y : Op (S × B)) (i : A × A) (j : B × B) :
    sectionAB (onSB A Y * onAS B X) i j = sliceR Y j * slice X i := by
  ext s t
  change (((1 : Op A) ⊗ₖ Y) * (X ⊗ₖ (1 : Op B)).submatrix (Equiv.prodAssoc A S B).symm
    (Equiv.prodAssoc A S B).symm) (i.1,s,j.1) (i.2,t,j.2) = _
  simp [slice,sliceR,Matrix.mul_apply,Fintype.sum_prod_type,
    Matrix.one_apply,ite_mul,mul_ite]

theorem section_S (X : Op (A × S)) (T : Op S) (i : A × A) :
    slice (QIT.oneKron T * X) i = T * slice X i := by
  ext s t
  change (((1 : Op A) ⊗ₖ T) * X) (i.1,s) (i.2,t) = _
  simp [slice,Matrix.mul_apply,Fintype.sum_prod_type,
    Matrix.one_apply,ite_mul]

theorem section_S' (X : Op (A × S)) (T : Op S) (i : A × A) :
    slice (X * QIT.oneKron T) i = slice X i * T := by
  ext s t
  change (X * ((1 : Op A) ⊗ₖ T)) (i.1,s) (i.2,t) = _
  simp [slice,Matrix.mul_apply,Fintype.sum_prod_type,
    Matrix.one_apply,ite_mul,mul_ite]

theorem mpow_inv (θ : Op S) (z : ℂ) : mpow θ (-z) * mpow θ z = 1 := by
  rw [← mpow_add,neg_add_cancel,mpow,flow_zero]

def memory (ρ : Op (A × S × B)) (t : ℝ) := mpow (dropR (dropL ρ)) (edgePoint t)

theorem section_forward (ρ : Op (A × S × B)) (t : ℝ) (i : A × A) (j : B × B) :
    sectionAB (forwardOrder ρ t) i j = emitB ρ t j * emitA ρ t i * memory ρ t := by
  unfold forwardOrder emitA emitB memory
  rw [Matrix.mul_assoc, onS, StarAlgHom.comp_apply,← map_mul,section_SB,section_S]
  simp only [Matrix.mul_assoc,mpow_inv,Matrix.mul_one]

theorem section_backward (ρ : Op (A × S × B)) (t : ℝ) (i : A × A) (j : B × B) :
    sectionAB (backwardOrder ρ t) i j = emitA ρ t i * emitB ρ t j * memory ρ t := by
  unfold backwardOrder emitA emitB memory
  rw [onS, StarAlgHom.comp_apply,← map_mul,section_AS,section_S']
  simp only [Matrix.mul_assoc,mpow_inv,Matrix.mul_one]

theorem hs_entries (X : Op A) :
    hsSq X = ∑ p : A × A, (star (X p.1 p.2) * X p.1 p.2).re := by
  simp only [hsSq,trace,diag_apply,Matrix.mul_apply,conjTranspose_apply,Complex.re_sum,
    Fintype.sum_prod_type]
  exact Finset.sum_comm

theorem hs_sections (X : Op (A × S × B)) :
    hsSq X = ∑ i, ∑ j, hsSq (sectionAB X i j) := by
  let e : ((A × A) × (B × B) × (S × S)) ≃ (A × S × B) × (A × S × B) :=
    ⟨fun p => ((p.1.1,p.2.2.1,p.2.1.1),(p.1.2,p.2.2.2,p.2.1.2)),
     fun p => ((p.1.1,p.2.1),(p.1.2.2,p.2.2.2),(p.1.2.1,p.2.2.1)),
     fun _ => rfl,fun _ => rfl⟩
  rw [hs_entries,← Equiv.sum_comp e,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun j _ => (hs_entries (sectionAB X i j)).symm

end Barrier


