import Barrier.Orders

noncomputable section
open Matrix TwoD Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]

variable {I J : Type} [Fintype I] [Fintype J]

/-- The output is coherent. Summing over its labels gives an isometric
emission which preserves the designated memory state. -/
structure Stationary (θ : Op S) (P : I → Op S) : Prop where
  iso : ∑ i, (P i)ᴴ * P i = 1
  fixed : ∑ i, P i * θ * (P i)ᴴ = θ

def slice (X : Op (A × S)) (i : A × A) : Op S :=
  Matrix.of fun s t => X (i.1,s) (i.2,t)

def sliceR (X : Op (S × B)) (j : B × B) : Op S :=
  Matrix.of fun s t => X (s,j.1) (t,j.2)

theorem slice_gram (X : Op (A × S)) :
    ∑ i, (slice X i)ᴴ * slice X i = dropL (Xᴴ * X) := by
  ext s t
  simp only [Matrix.sum_apply,Matrix.mul_apply,conjTranspose_apply,slice,dropL,
    of_apply,Fintype.sum_prod_type]
  exact Finset.sum_comm

theorem slice_out (X : Op (A × S)) :
    ∑ i, slice X i * (slice X i)ᴴ = dropL (X * Xᴴ) := by
  ext s t
  simp only [Matrix.sum_apply,Matrix.mul_apply,conjTranspose_apply,slice,dropL,
    of_apply,Fintype.sum_prod_type]

theorem stationary_slices {θ : Op S} (hp : θ.PosDef) {X : Op (A × S)} (t : ℝ)
    (hin : dropL (Xᴴ * X) = θ) (hout : dropL (X * Xᴴ) = θ) :
    Stationary θ (fun i => slice X i * mpow θ (-edgePoint t)) := by
  let T := mpow θ (-edgePoint t)
  have he : Tᴴ * θ * T = 1 := by
    have hx := mpow_cancel hp (-t)
    rw [mpow_adj,map_neg,edge_flip,neg_neg] at hx
    unfold T
    rw [mpow_adj,map_neg,edge_flip]
    exact hx
  constructor
  · change ∑ i, (slice X i * T)ᴴ * (slice X i * T) = 1
    simp only [conjTranspose_mul, Matrix.mul_assoc,← Matrix.mul_sum]
    simp_rw [← Matrix.mul_assoc (slice X _)ᴴ]
    rw [← Matrix.sum_mul,slice_gram,hin,← Matrix.mul_assoc,he]
  · change ∑ i, slice X i * T * θ * (slice X i * T)ᴴ = θ
    have hu : T * θ * Tᴴ = 1 := mpow_cancel hp t
    simp only [conjTranspose_mul, Matrix.mul_assoc]
    simp_rw [← Matrix.mul_assoc θ,← Matrix.mul_assoc T,hu,Matrix.one_mul]
    exact (slice_out X).trans hout

def emitA (ρ : Op (A × S × B)) (t : ℝ) (i : A × A) :=
  slice (mpow (leftTwo ρ) (edgePoint t)) i * mpow (dropR (dropL ρ)) (-edgePoint t)

def emitB (ρ : Op (A × S × B)) (t : ℝ) (i : B × B) :=
  sliceR (mpow (dropL ρ) (edgePoint t)) i * mpow (dropR (dropL ρ)) (-edgePoint t)

variable {ρ : Op (A × S × B)}

theorem emitA_stationary (h : State ρ) (hp : ρ.PosDef) (t : ℝ) :
    Stationary (dropR (dropL ρ)) (emitA ρ t) := by
  obtain ⟨ha,_,hs⟩ := h.full_marginals hp
  apply stationary_slices hs (X := mpow (leftTwo ρ) (edgePoint t))
  · rw [mpow_gram ha]
    exact QIT.ptrL_margAB ρ
  · rw [mpow_gram' ha]
    exact QIT.ptrL_margAB ρ

theorem emitB_stationary (h : State ρ) (hp : ρ.PosDef) (t : ℝ) :
    Stationary (dropR (dropL ρ)) (emitB ρ t) := by
  obtain ⟨_,hb,hs⟩ := h.full_marginals hp
  let X := mpow (dropL ρ) (edgePoint t)
  let e := Equiv.prodComm B S
  have hin : Xᴴ * X = dropL ρ := mpow_gram hb t
  have hout : X * Xᴴ = dropL ρ := mpow_gram' hb t
  apply stationary_slices hs (X := X.submatrix e e)
  · rw [conjTranspose_submatrix,submatrix_mul_equiv,hin]
    rfl
  · rw [conjTranspose_submatrix,submatrix_mul_equiv,hout]
    rfl

theorem Stationary.then_emit {θ : Op S} {P : I → Op S} {Q : J → Op S}
    (p : Stationary θ P) (q : Stationary θ Q) :
    Stationary θ (fun x : I × J => Q x.2 * P x.1) := by
  constructor
  · simp only [Fintype.sum_prod_type,conjTranspose_mul,Matrix.mul_assoc]
    simp_rw [← Matrix.mul_assoc (Q _)ᴴ,← Matrix.mul_sum,← Matrix.sum_mul,q.iso,Matrix.one_mul]
    exact p.iso
  · rw [Fintype.sum_prod_type,Finset.sum_comm]
    simp only [conjTranspose_mul, Matrix.mul_assoc]
    simp_rw [← Matrix.mul_assoc θ,← Matrix.mul_assoc (P _),← Matrix.mul_sum,
      ← Matrix.sum_mul,p.fixed]
    simpa only [Matrix.mul_assoc] using q.fixed

theorem Stationary.reindex {θ : Op S} {P : I → Op S} (h : Stationary θ P) (e : J ≃ I) :
    Stationary θ (P ∘ e) :=
  ⟨(Fintype.sum_equiv e _ (fun i => (P i)ᴴ * P i) (fun _ => rfl)).trans h.iso,
    (Fintype.sum_equiv e _ (fun i => P i * θ * (P i)ᴴ) (fun _ => rfl)).trans h.fixed⟩

end Barrier


