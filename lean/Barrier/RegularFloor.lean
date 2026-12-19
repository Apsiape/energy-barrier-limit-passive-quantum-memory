import Barrier.SecantBridge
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

/-- The same logarithm estimate works under a norm cap, without trace normalization. -/
theorem operator_log [Nonempty A] (hx : X.PosDef) (hb : 0 ≤ b)
    (hu : ‖X‖ ≤ 1) (hl : Real.exp (-b) • (1:Op A) ≤ X) :
    ‖QIT.mlog X‖ ≤ b := by
  have hi : IsStrictlyPositive (1:Op A) := PosDef.one.isStrictlyPositive
  have ha : X ≤ Real.exp b • (1:Op A) :=
    herm_order hx.isHermitian (hu.trans (Real.one_le_exp_iff.mpr hb))
  have hd : (1:Op A) ≤ Real.exp b • X := by
    have ht := smul_le_smul_of_nonneg_left hl (Real.exp_pos b).le
    rwa [smul_smul,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_smul] at ht
  have he := log_band hx.isStrictlyPositive hi hb ha hd
  rw [CFC.log_one,neg_zero,sub_zero,norm_neg] at he
  exact he

theorem sandwich_floor (hg : G.IsHermitian) (hl : L.IsHermitian)
    (hi : G*L = 1) (hj : L*G = 1) (hn : ‖L‖ ≤ Real.exp r) :
    Real.exp (-(2*r)) • (1:Alg d) ≤ G*1*G := by
  have ht := sandwich_mono (commuting_sandwich hl PosSemidef.one (Commute.one_right L) hn) hg
  rw [sandwich_back hj hi,Matrix.mul_smul,Matrix.smul_mul,exp_square] at ht
  have hu := smul_le_smul_of_nonneg_left ht (Real.exp_pos (-(2*r))).le
  rwa [smul_smul,← Real.exp_add,neg_add_cancel,Real.exp_zero,one_smul] at hu

def small (r w : ℝ) := Real.exp (-(w+3*r))

theorem small_norm (hk : 1 < m) (hg : ‖G‖ ≤ Real.exp r)
    (hd : (Fintype.card (Config d):ℝ) ≤ Real.exp r) (w : ℝ) :
    sn m (G * (small r w • (1:Alg d)) * G) ≤ Real.exp (-w) := by
  have := config_ne d
  have ht := sn_le_op hk (1:Alg d)
  rw [norm_one,mul_one] at ht
  rw [Matrix.mul_smul,Matrix.smul_mul,sn_smul hk,small,abs_of_pos (Real.exp_pos _)]
  apply (mul_le_mul_of_nonneg_left ((sn_sandwich hk _ _ hg).trans
    (mul_le_mul_of_nonneg_left (ht.trans hd) (sq_nonneg _))) (Real.exp_pos _).le).trans_eq
  rw [exp_square,← Real.exp_add,← Real.exp_add]
  ring_nf

end Barrier.Nested


