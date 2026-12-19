import Barrier.PairSupport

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

abbrev Layout (m n : ℕ) := (Fin m ⊕ Fin n) ≃ Fin (m+n)

def splitRows (e : Layout m n) (X : Type) :
    (Fin (m+n) → X) ≃ (Fin m → X) × (Fin n → X) :=
  (Equiv.arrowCongr e.symm (Equiv.refl X)).trans (Equiv.sumArrowEquivProdArrow _ _ _)

def place (e : Layout m n) (X : Op (Registers A B m)) (Y : Op (Registers A B n)) :=
  localPerm (paired X Y) (splitRows e A) (splitRows e B)

theorem place_apply (e : Layout m n) (X : Op (Registers A B m)) (Y : Op (Registers A B n))
    (u v : Registers A B (m+n)) :
    place e X Y u v =
    X (fun i => u.1 (e (.inl i)),fun i => u.2 (e (.inl i)))
      (fun i => v.1 (e (.inl i)),fun i => v.2 (e (.inl i))) *
    Y (fun i => u.1 (e (.inr i)),fun i => u.2 (e (.inr i)))
      (fun i => v.1 (e (.inr i)),fun i => v.2 (e (.inr i))) := rfl

theorem place_mul (e : Layout m n) (X X' : Op (Registers A B m)) (Y Y' : Op (Registers A B n)) :
    place e X Y * place e X' Y' = place e (X * X') (Y * Y') := by
  unfold place localPerm paired
  rw [submatrix_mul_equiv,submatrix_mul_equiv,mul_kronecker_mul]

theorem place_adj (e : Layout m n) (X : Op (Registers A B m)) (Y : Op (Registers A B n)) :
    (place e X Y)ᴴ = place e Xᴴ Yᴴ := by
  unfold place localPerm paired
  rw [conjTranspose_submatrix,conjTranspose_submatrix,conjTranspose_kronecker]

theorem place_trace (e : Layout m n) (X : Op (Registers A B m)) (Y : Op (Registers A B n)) :
    trace (place e X Y) = trace X * trace Y := by
  unfold place localPerm paired
  rw [QIT.trace_submatrix_equiv',QIT.trace_submatrix_equiv',trace_kronecker]

theorem place_word (e : Layout m n) (Z : Fin (m+n) → Op (A × B)) :
    place e (pairWord (fun i => Z (e (.inl i)))) (pairWord (fun i => Z (e (.inr i)))) =
      pairWord Z := by
  ext u v
  rw [place_apply,pairWord_apply,pairWord_apply,pairWord_apply]
  exact (Fintype.prod_sum_type (fun i => Z (e i) (u.1 (e i),u.2 (e i)) (v.1 (e i),v.2 (e i)))).symm.trans
    (e.prod_comp (fun i => Z i (u.1 i,u.2 i) (v.1 i,v.2 i)))

theorem place_product (e : Layout m n) (η : Op (A × B)) :
    place e (copies η m) (copies η n) = copies η (m+n) :=
  place_word e (fun _ => η)

theorem place_difference (e : Layout m n) {M : Op (Registers A B m)}
    (hm : M * copies η m = τ - copies η m) :
    place e M 1 * copies η (m+n) = place e τ (copies η n) - copies η (m+n) := by
  rw [← place_product e,place_mul,hm,Matrix.one_mul]
  ext i j
  rw [Matrix.sub_apply,place_apply,place_apply,place_apply,Matrix.sub_apply,sub_mul]

theorem place_weight (e : Layout m n) (M : Op (Registers A B m)) (he : State η) :
    weightSq (copies η (m+n)) (place e M 1) = weightSq (copies η m) M := by
  rw [weightSq,← place_product e,place_adj,place_mul,place_mul,place_trace,conjTranspose_one,
    Matrix.one_mul,Matrix.mul_one,(he.copied _).2,mul_one]
  rfl

theorem place_average (τ : Op (Registers A B m)) (η : Op (A × B))
    (e : I → Layout m n) (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) :
    LocalMix (paired τ (copies η n)) (∑ i, p i • place (e i) τ (copies η n)) :=
  ⟨I,inferInstance,p,fun i => splitRows (e i) A,fun i => splitRows (e i) B,hp,hs,rfl⟩

end Barrier


