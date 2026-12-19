import Barrier.SecantPair
noncomputable section
open Matrix TwoD TwoD.B Set MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier.Nested
open Multi
open SquareTrace Schatten
set_option linter.unusedSectionVars false
variable {A B D : Type} [Fintype A] [Fintype B] [Fintype D]
  [DecidableEq A] [DecidableEq B] [DecidableEq D]
variable {ρ σ τ X Y T U V : Op A} {a b c u v s t p q r : ℝ}
variable {f g : ℝ → Op A}

open Block Propagation
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
variable {H η ξ : Alg d} {B₀ : Block.Circuit d} {m : ℝ} {k : ℕ}

open Thermal Thermal.Visible
open scoped ComplexConjugate
variable {I : Type} [Fintype I] {P Q R : Finset S} {z : ℂ}
variable {J K : I → Alg d} {W G L M N : Alg d}

open Example
variable {Φ Ψ : ChannelSpace d}

open NormedSpace

theorem log_nat (hx : X.PosDef) (k : ℕ) :
    QIT.mlog (X^k) = (k:ℝ) • QIT.mlog X := by
  have hh : IsSelfAdjoint ((k:ℝ) • QIT.mlog X) :=
    (log_herm X).smul (show IsSelfAdjoint (k:ℝ) by simp [IsSelfAdjoint])
  have he : exp ((k:ℝ) • QIT.mlog X) = X^k := by
    rw [Nat.cast_smul_eq_nsmul,Matrix.exp_nsmul]
    exact congrArg (fun Z => Z^k) (CFC.exp_log _ hx.isStrictlyPositive)
  rw [← he]
  exact CFC.log_exp _ hh

theorem exp_neg_log (hx : X.PosDef) : exp (-QIT.mlog X) = X⁻¹ := by
  symm
  apply Matrix.inv_eq_left_inv
  have he : exp (QIT.mlog X) = X := CFC.exp_log _ hx.isStrictlyPositive
  nth_rw 2 [← he]
  rw [← Matrix.exp_add_of_commute _ _ (Commute.refl (QIT.mlog X)).neg_left,neg_add_cancel,exp_zero]

theorem inv_scale (hx : X.PosDef) (ha : 0 < a) : (a • X)⁻¹ = a⁻¹ • X⁻¹ := by
  apply Matrix.inv_eq_left_inv
  rw [Matrix.smul_mul,Matrix.mul_smul,inv_l hx.isUnit,smul_smul,inv_mul_cancel₀ ha.ne',one_smul]

theorem exp_scaled_log [Nonempty A] (hx : X.PosDef) (t : ℝ) :
    exp (t • QIT.mlog X) = positivePower X t := by
  rw [pp_flow hx,flow,Complex.coe_smul]

end Barrier.Nested


