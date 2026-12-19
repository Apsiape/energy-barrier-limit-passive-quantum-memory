import Barrier.RecordGram

noncomputable section
open Matrix TwoD Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]

def blocksAB (X : Op (A × S × B)) (x : (A × B) × (A × B)) :=
  sectionAB X (x.1.1,x.2.1) (x.1.2,x.2.2)

theorem rec_blocks (X : Op (A × S × B)) :
    recState 1 (blocksAB X) = ends (X * Xᴴ) := by
  ext a b
  simp only [recState,blocksAB,Matrix.mul_one,ends,of_apply,trace,diag_apply,
    Matrix.mul_apply,conjTranspose_apply,sectionAB,Fintype.sum_prod_type]
  -- Bring the memory trace in front of both private labels.
  conv_lhs =>
    arg 2; ext
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext; arg 2; ext
    rw [Finset.sum_comm]

theorem weight_blocks (X Y : Op (A × S × B)) :
    weight 1 (fun x => blocksAB X x - blocksAB Y x) = hs (X-Y) := by
  let e : ((A × A) × (B × B)) ≃ ((A × B) × (A × B)) :=
    ⟨fun x => ((x.1.1,x.2.1),x.1.2,x.2.2),fun x => ((x.1.1,x.2.1),x.1.2,x.2.2),
      fun _ => rfl,fun _ => rfl⟩
  rw [weight,hs,hs_sections,← Equiv.sum_comp e,Fintype.sum_prod_type]
  apply congrArg Real.sqrt
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [weightSq,Matrix.mul_one,trace_mul_comm]
  rfl

theorem forward_pair {ρ : Op (A × S × B)} (h : State ρ) (hp : ρ.PosDef) (t : ℝ) :
    recState 1 (blocksAB (forwardOrder ρ t)) =
      pairOut (dropR (dropL ρ)) (emitA ρ t) (emitB ρ t) := by
  have he (x) : blocksAB (forwardOrder ρ t) x =
      pairK (emitA ρ t) (emitB ρ t) x * memory ρ t := section_forward ρ t _ _
  have hw : memory ρ t * (memory ρ t)ᴴ = dropR (dropL ρ) :=
    mpow_gram' (h.full_marginals hp).2.2 t
  ext a b
  simp only [pairOut,recState,of_apply,he,Matrix.mul_one,conjTranspose_mul,Matrix.mul_assoc]
  simp_rw [← Matrix.mul_assoc (memory ρ t),hw]

theorem variation_swap (X Y : Op A) : variation X Y = variation Y X := by
  rw [variation,variation,← neg_sub Y X]
  rw [traceNorm,traceNorm,conjTranspose_neg,neg_mul_neg]

theorem two_outputs {ρ : Op (A × S × B)} (h : State ρ) (hp : ρ.PosDef) (t : ℝ) :
    variation (pairOut (dropR (dropL ρ)) (emitA ρ t) (emitB ρ t)) (ends ρ) ≤
      hs (mpow ρ (edgePoint t) - forwardOrder ρ t) := by
  have hf := pair_state h.right.left (emitA_stationary h hp t) (emitB_stationary h hp t)
  have he : recState 1 (blocksAB (mpow ρ (edgePoint t))) = ends ρ := by
    rw [rec_blocks,mpow_gram' hp]
  rw [← forward_pair h hp] at hf
  rw [variation_swap,← he,← forward_pair h hp,← weight_blocks]
  apply variation_rec (W := 1) (by simp) _ hf
  rw [he]
  exact h.outer

end Barrier


