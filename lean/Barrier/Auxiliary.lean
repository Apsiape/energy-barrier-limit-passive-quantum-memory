import Barrier.MeterDPI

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

theorem dropL_sum (X : I → Op (A × B)) :
    dropL (∑ i, X i) = ∑ i, dropL (X i) := by
  ext a b
  simp only [dropL,Matrix.sum_apply,of_apply]
  exact Finset.sum_comm

theorem dropR_sum (X : I → Op (A × B)) :
    dropR (∑ i, X i) = ∑ i, dropR (X i) := by
  ext a b
  simp only [dropR,Matrix.sum_apply,of_apply]
  exact Finset.sum_comm

theorem steer_trace_left (X : Op ((A × B) × E)) (M : Op E) :
    dropL (steer X M) = steer (dropL (regroup X)) M := by
  ext a b
  simp only [dropL,steer,regroup,of_apply,submatrix_apply,Finset.mul_sum]
  conv_rhs =>
    arg 2; ext
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  rfl

def scoreAfter (P : POVM E) (X : Op ((A × B) × E)) :=
  ∑ w, contribution (steer X (P.effect w))

theorem entropy_after (P : POVM E) {X : Op ((A × B) × E)} (h : X.PosSemidef) :
    (∑ w, branchH (dropR (steer X (P.effect w)))) ≤ branchH (dropR (dropR X)) := by
  have hi (w) : (dropR (steer X (P.effect w))).PosSemidef :=
    QIT.ptrR_posSemidef (steer_positive h P _)
  have he := branchH_sum hi
  rwa [← dropR_sum,steer_sum] at he

theorem forget_meter (P : POVM E) {X : I → Op ((A × B) × E)}
    (h : ∀ i, (X i).PosSemidef) :
    scoreAfter P (∑ i, X i) ≤ branchH (dropL (regroup (∑ i, X i))) -
      (∑ i, branchH (dropL (regroup (X i)))) + 2 * ∑ i, branchH (dropR (dropR (X i))) := by
  let Y i := dropL (regroup (X i))
  let Z i w := steer (X i) (P.effect w)
  have hy i : (Y i).PosSemidef :=
    QIT.ptrR_posSemidef (((h i).submatrix (Equiv.prodAssoc A B E).symm).submatrix (Equiv.prodComm _ _))
  have hz i w : (Z i w).PosSemidef := steer_positive (h i) P w
  have hx : dropL (regroup (∑ i, X i)) = ∑ i, Y i := by
    rw [show regroup (∑ i, X i) = ∑ i, regroup (X i) by
      ext a b; simp [regroup,Matrix.sum_apply]]
    exact dropL_sum _
  have hu (w) : contribution (steer (∑ i, X i) (P.effect w)) ≤
      branchH (steer (∑ i, Y i) (P.effect w)) -
        (∑ i, branchH (steer (Y i) (P.effect w))) + 2 * ∑ i, branchH (dropR (Z i w)) := by
    have hb := forget_auxiliary (X := fun i => Z i w) (fun i => hz i w)
    unfold Z at *
    rw [← steer_add_list,steer_trace_left,hx] at hb
    simp_rw [steer_trace_left] at hb
    exact hb
  rw [scoreAfter,hx]
  apply (Finset.sum_le_sum (fun w _ => hu w)).trans
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum]
  apply add_le_add
  · rw [Finset.sum_comm (f := fun w i => branchH (steer (Y i) (P.effect w)))]
    exact measured_holevo P hy
  · rw [Finset.sum_comm]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => entropy_after P (h i))
      (by norm_num)

end Barrier


