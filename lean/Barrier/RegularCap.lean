import Barrier.RegularFloor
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

theorem small_cap (hk : 1 < m) (hg : ‖G‖ ≤ Real.exp r)
    (hd : (Fintype.card (Config d):ℝ) ≤ Real.exp r)
    (hM : sn m M = 1) (w : ℝ) :
    sn m (M + G * (small r w • (1:Alg d)) * G) ≤ 1 + Real.exp (-w) := by
  apply (sn_add hk _ _).trans
  rw [hM]
  exact add_le_add le_rfl (small_norm hk hg hd w)

theorem small_floor (hg : G.IsHermitian) (hl : L.IsHermitian)
    (hi : G*L = 1) (hj : L*G = 1) (hn : ‖L‖ ≤ Real.exp r)
    (hm : M.PosSemidef) (w : ℝ) :
    Real.exp (-(w+5*r)) • (1:Alg d) ≤ M + G * (small r w • (1:Alg d)) * G := by
  apply le_add_of_nonneg_of_le hm.nonneg
  rw [Matrix.mul_smul,Matrix.smul_mul,small]
  have he := smul_le_smul_of_nonneg_left (sandwich_floor hg hl hi hj hn)
    (Real.exp_pos (-(w+3*r))).le
  rwa [smul_smul,← Real.exp_add,show -(w+3*r)+-(2*r) = -(w+5*r) by ring] at he

theorem small_log (hk : 1 < m) (hw : 0 ≤ t) (hr : 0 ≤ r) (hm : M.PosDef)
    (hu : sn m M ≤ 1+Real.exp (-t))
    (hl : Real.exp (-(t+5*r)) • (1:Alg d) ≤ M) :
    let a := sn m M
    0 < a ∧ Real.log a ≤ Real.exp (-t) ∧
    ‖QIT.mlog (a⁻¹ • M)‖ ≤ t+8*r+1 := by
  have := config_ne d
  intro a
  have ha : 0 < a := sn_strict (zero_lt_one.trans hk) hm.isStrictlyPositive
  have ht : Real.log a ≤ Real.exp (-t) :=
    (Real.log_le_sub_one_of_pos ha).trans (by unfold a; linarith)
  refine ⟨ha,ht,operator_log (hm.smul (inv_pos.mpr ha)) (by positivity) ?_ ?_⟩
  · apply (op_le_sn (zero_lt_one.trans hk) _).trans
    rw [sn_smul hk,abs_of_pos (inv_pos.mpr ha),inv_mul_le_iff₀ ha,mul_one]
  have ha' : a ≤ Real.exp 1 := (Real.log_le_iff_le_exp ha).mp
    (ht.trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw)))
  apply le_trans _ (smul_le_smul_of_nonneg_left hl (inv_pos.mpr ha).le)
  rw [smul_smul]
  apply smul_le_smul_of_nonneg_right _ zero_le_one
  rw [le_inv_mul_iff₀ ha]
  apply (mul_le_mul_of_nonneg_right ha' (Real.exp_pos _).le).trans
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith

end Barrier.Nested


