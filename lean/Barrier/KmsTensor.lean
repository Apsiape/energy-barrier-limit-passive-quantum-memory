import Barrier.PulseBudget
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder ComplexConjugate
open TwoD TwoD.B
namespace Barrier.Production
open Schatten
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]
  {K H U : Op S} {β t u v T : ℝ} {P : Propagator S} {L : ℝ → SuperC S}

theorem block_left (W : Op S) (X : Op (A × S)) (a b : A) :
    block (withSystem A W * X) a b = W * block X a b := by
  change block (((1:Op A) ⊗ₖ W) * X) a b = _
  ext
  simp [block,Matrix.mul_apply,Fintype.sum_prod_type,kroneckerMap_apply,Matrix.one_apply,ite_mul]

theorem block_right (W : Op S) (X : Op (A × S)) (a b : A) :
    block (X * withSystem A W) a b = block X a b * W := by
  change block (X * ((1:Op A) ⊗ₖ W)) a b = _
  ext
  simp [block,Matrix.mul_apply,Fintype.sum_prod_type,kroneckerMap_apply,Matrix.one_apply,
    ite_mul,mul_ite]

theorem block_adj (X : Op (A × S)) (a b : A) :
    block Xᴴ a b = (block X b a)ᴴ := rfl

theorem kms_blocks (W : Op S) (X Y : Op (A × S)) :
    (kms (withSystem A W) X Y).re =
      ∑ a, ∑ b, (kms W (block X a b) (block Y a b)).re := by
  rw [kms,trace_blocks,Finset.sum_comm]
  simp only [block_left,block_right,block_adj,Complex.re_sum,kms]

theorem mass_pos [Nonempty S] (hk : (β • H).IsHermitian) : 0 < partition β H := by
  simpa [partition,boltz,Schatten.weight] using weight_pos hk.neg

theorem kms_unscale [Nonempty S] (hk : (β • H).IsHermitian) (X Y : Op S) :
    partition β H * (kms (G β H) X Y).re =
      (kms (boltz (1/2) (β • H)) X Y).re := by
  have hp := mass_pos hk
  have he : boltz (1/2) (β • H) = boltz (β/2) H := by
    rw [boltz,boltz,smul_smul,show -(1/2:ℝ)*β = -(β/2) by ring]
  rw [he,kms,kms,G,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.smul_mul,trace_smul,trace_smul,Complex.real_smul,Complex.real_smul,
    Complex.re_ofReal_mul,Complex.re_ofReal_mul]
  rw [← mul_assoc (Real.sqrt _)⁻¹,← sq,inv_pow,Real.sq_sqrt hp.le,
    mul_inv_cancel_left₀ hp.ne']

theorem loss_eq [Nonempty S] (hk : (β • H).IsHermitian) (M : SuperC S) (X : Op (A × S)) :
    loss (β • H) M X = ∑ a, ∑ b,
      partition β H * (-(kms (G β H) (block X a b) (M (block X a b))).re) := by
  rw [loss,withSystem,boltz_map]
  change -(kms (withSystem A _) X _).re = _
  rw [kms_blocks]
  simp only [mul_neg,kms_unscale hk,← Finset.sum_neg_distrib]
  rfl


end Barrier.Production

