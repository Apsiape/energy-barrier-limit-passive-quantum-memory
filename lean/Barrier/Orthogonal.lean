import Barrier.Placement

noncomputable section
open Matrix TwoD Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]

open Filter Topology SquareTrace
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

variable {m n : ℕ} {τ : Op (Registers A B m)} {η : Op (A × B)}

def Apart (e f : Layout m n) : Prop :=
  ∃ i : Fin m, ∀ j, j ≠ i → ∀ k, e (.inl j) ≠ f (.inl k)

theorem trace_off_word (he : State η) (hp : ∀ i, matchedPair τ i = η)
    (e : Layout m n) (X : Fin (m+n) → Op (A × B)) (i : Fin m)
    (hx : ∀ j, j ≠ i → X (e (.inl j)) = 1) :
    trace ((place e τ (copies η n) - copies η (m+n)) * pairWord X) = 0 := by
  rw [← place_product e,← place_word e,Matrix.sub_mul,trace_sub,
    place_mul,place_mul,place_trace,place_trace,pairWord_agree hp he i _ hx,sub_self]

theorem trace_off_product (he : State η) (hp : ∀ i, matchedPair τ i = η)
    {e f : Layout m n} (ha : Apart e f) (Z : Fin m → Op (A × B)) :
    trace ((place e τ (copies η n) - copies η (m+n)) * place f (pairWord Z) 1) = 0 := by
  let X (k : Fin (m+n)) := Sum.elim Z (fun _ : Fin n => 1) (f.symm k)
  have hu : place f (pairWord Z) 1 = pairWord X := by
    have h := place_word f X
    simpa [X,pairWord_one] using h
  obtain ⟨i,hi⟩ := ha
  rw [hu]
  apply trace_off_word he hp e X i
  intro j hj
  unfold X
  cases h : f.symm (e (.inl j)) with
  | inr k => rfl
  | inl k => exact (hi j hj k (by rw [← h,Equiv.apply_symm_apply])).elim

theorem off_expansion (f : Layout m n) (M : Op (Registers A B m)) :
    place f M 1 =
      ∑ x, ∑ y, M x y • place f (Matrix.single x y (1:ℂ)) 1 := by
  ext u v
  simp only [Matrix.sum_apply,Matrix.smul_apply,place_apply,smul_eq_mul,← mul_assoc,
    ← Finset.sum_mul]
  congr 1
  simp [Matrix.single_apply,ite_and]

theorem trace_off (he : State η) (hp : ∀ i, matchedPair τ i = η)
    {e f : Layout m n} (ha : Apart e f) (M : Op (Registers A B m)) :
    trace ((place e τ (copies η n) - copies η (m+n)) * place f M 1) = 0 := by
  rw [off_expansion]
  simp only [Finset.mul_sum,Matrix.mul_smul,Matrix.trace_sum,trace_smul,← pairWord_single,
    trace_off_product he hp ha,smul_zero,Finset.sum_const_zero]

theorem place_orthogonal (he : State η) (hp : ∀ i, matchedPair τ i = η)
    {M : Op (Registers A B m)} (hm : M * copies η m = τ - copies η m)
    {e f : Layout m n} (ha : Apart e f) :
    trace (place e M 1 * copies η (m+n) * (place f M 1)ᴴ) = 0 := by
  rw [place_difference e hm,place_adj,conjTranspose_one,trace_off he hp ha]

end Barrier


