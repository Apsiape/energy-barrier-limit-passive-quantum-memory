import Barrier.Lottery
noncomputable section
open Matrix Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
open TwoD TwoD.B
namespace Barrier.Uniform
open Assembly
set_option linter.unusedSectionVars false
variable {A B E F Y Z I : Type} [Fintype A] [Fintype B] [Fintype E] [Fintype F]
  [Fintype Y] [Fintype Z] [Fintype I] [DecidableEq A] [DecidableEq B] [DecidableEq E]
  [DecidableEq F] [DecidableEq Y] [DecidableEq Z] [DecidableEq I]



variable {C D S : Type} [Fintype C] [Fintype D] [Fintype S] [DecidableEq C] [DecidableEq D] [DecidableEq S]

/-- Give the unused columns of a coisometry a fixed output label. -/
def pad (a₀ : A) (T : Matrix S ((A × I) ⊕ S) ℂ) : I ⊕ S → Matrix A S ℂ
  | .inl i => Matrix.of fun a s => T s (.inl (a,i))
  | .inr i => Matrix.of fun a s => if a = a₀ then T s (.inr i) else 0

theorem pad_sum (a₀ : A) {T : Matrix S ((A × I) ⊕ S) ℂ} (ht : T * Tᴴ = 1) :
    ∑ i, (pad a₀ T i)ᴴ * pad a₀ T i = 1 := by
  ext s t
  have he := congrArg (fun X : Op S => X t s) ht
  simp only [Matrix.mul_apply,conjTranspose_apply,Fintype.sum_sum_type,
    Fintype.sum_prod_type,Matrix.one_apply] at he
  simp only [Matrix.sum_apply,Matrix.mul_apply,conjTranspose_apply,Fintype.sum_sum_type,
    Matrix.one_apply,pad,of_apply]
  rw [Finset.sum_comm]
  simpa [apply_ite (starRingEnd ℂ),ite_mul,mul_ite,mul_comm,eq_comm] using he

theorem pad_mul (a₀ : A) {T : Matrix S ((A × I) ⊕ S) ℂ}
    {V : Matrix B S ℂ} {W : Matrix B (A × I) ℂ} (he : V * T = fromCols W 0)
    (a : A) (b : B) :
    ∀ i, ∑ s, pad a₀ T i a s * V b s =
      Sum.elim (fun j => W b (a,j)) (fun _ : S => (0:ℂ)) i := by
  rintro (j|j)
  · have hf := congrArg (fun X => X b (Sum.inl (a,j))) he
    simpa [pad,Matrix.mul_apply,mul_comm] using hf
  · have hf := congrArg (fun X => X b (Sum.inr j)) he
    by_cases ha : a = a₀
    · subst a
      simpa [pad,Matrix.mul_apply,mul_comm] using hf
    simp [pad,ha]

end Barrier.Uniform

