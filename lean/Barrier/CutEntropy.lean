import Barrier.PairClose
import Barrier.MixChannel

noncomputable section
open Matrix TwoD Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]

variable {I J : Type} [Fintype I] [Fintype J] {θ : Op S}
  {P : A × A → Op S} {Q : B × B → Op S} {U : I → Op S} {V : J → Op S}

open Example

/-- Keep the visible first list and the memory at the cut. -/
def keepMemory (P : A × A → Op S) (θ : Op S) : Op (A × S) :=
  Matrix.of fun x y => ∑ i, (P (x.1,i) * θ * (P (y.1,i))ᴴ) x.2 y.2

theorem memory_marginal (p : Stationary θ P) : dropL (keepMemory P θ) = θ := by
  have ht := p.fixed
  rw [Fintype.sum_prod_type] at ht
  ext x y
  exact (show dropL (keepMemory P θ) x y =
    (∑ a, ∑ i, P (a,i) * θ * (P (a,i))ᴴ) x y by
      simp only [dropL,keepMemory,Matrix.sum_apply,of_apply]).trans
        (congrArg (fun X => X x y) ht)

theorem keep_state (h : State θ) (p : Stationary θ P) : State (keepMemory P θ) := by
  let F (i : A) : Matrix (A × S) S ℂ := Matrix.of fun x s => P (x.1,i) x.2 s
  have he : keepMemory P θ = ∑ i, F i * θ * (F i)ᴴ := by
    ext x y
    simp [F,keepMemory,Matrix.mul_apply,Matrix.sum_apply]
  constructor
  · rw [he]
    exact posSemidef_sum _ fun i _ => h.1.mul_mul_conjTranspose_same _
  · exact (QIT.trace_ptrL _).symm.trans ((congrArg trace (memory_marginal p)).trans h.2)

def readK (Q : B × B → Op S) (x : B × S) : Matrix B S ℂ :=
  Matrix.of fun b s => Q (b,x.1) x.2 s

theorem readK_tp (q : Stationary θ Q) : ∑ x, (readK Q x)ᴴ * readK Q x = 1 := by
  rw [← q.iso]
  ext s t
  simp only [Matrix.sum_apply,Fintype.sum_prod_type,readK,Matrix.mul_apply,
    conjTranspose_apply,of_apply]
  conv_lhs =>
    arg 2; ext; rw [Finset.sum_comm]
  rw [Finset.sum_comm]

theorem readK_act (q : Stationary θ Q) (X : Op S) (b c : B) :
    (packChannel (readK Q) (readK_tp q)).act X b c =
      ∑ j, trace (Q (b,j) * X * (Q (c,j))ᴴ) := by
  rw [pack_act]
  simp only [Matrix.sum_apply,Fintype.sum_prod_type,trace,diag_apply,Matrix.mul_apply,
    readK,conjTranspose_apply,of_apply]

theorem pair_channel (q : Stationary θ Q) (P : A × A → Op S) :
    pairOut θ P Q = extend (packChannel (readK Q) (readK_tp q)).act (keepMemory P θ) := by
  ext a b
  have he : (Matrix.of fun x y => keepMemory P θ (a.1,x) (b.1,y)) =
      ∑ i, P (a.1,i) * θ * (P (b.1,i))ᴴ := by
    ext; simp [keepMemory,Matrix.sum_apply]
  rw [extend,of_apply,readK_act q,he]
  simp only [pairOut,recState,pairK,of_apply,Fintype.sum_prod_type,Matrix.mul_sum,
    Matrix.sum_mul,trace_sum,conjTranspose_mul,Matrix.mul_assoc]
  exact Finset.sum_comm

/-- Discard the private A label at the cut, then apply the entire B list
as a single local channel. The retained memory has marginal θ. -/
theorem pair_formation (h : State θ) (p : Stationary θ P) (q : Stationary θ Q) :
    EF (pairOut θ P Q) ≤ H θ := by
  have hk := keep_state h p
  rw [pair_channel q]
  apply (hk.EF_channel _).trans
  rw [← hk.EF_swap]
  apply hk.swapped.EF_le_entropy.trans_eq
  exact congrArg H (memory_marginal p)

end Barrier


