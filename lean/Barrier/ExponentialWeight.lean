import Barrier.SpatialEvolution

noncomputable section
open Matrix TwoD Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]


open SquareTrace
namespace Schatten
variable {p q : ℝ} {X Y : Op A}

open NormedSpace
variable {K L W T : Op A}


def weight (K : Op A) := (trace (exp K)).re

theorem exp_strict (hk : K.IsHermitian) : IsStrictlyPositive (exp K) :=
  (Matrix.isUnit_exp K).isStrictlyPositive hk.isSelfAdjoint.exp_nonneg

theorem weight_pos [Nonempty A] (hk : K.IsHermitian) : 0 < weight K :=
  (Complex.pos_iff.mp (exp_strict hk).posDef.trace_pos).1

theorem mass_of_exp (hk : K.IsHermitian) :
    trace (exp K) = (weight K : ℂ) := by
  apply Complex.ext
  · rfl
  exact (Complex.nonneg_iff.mp (exp_strict hk).posDef.posSemidef.trace_nonneg).2.symm

theorem exp_state [Nonempty A] (hk : K.IsHermitian) :
    State ((weight K)⁻¹ • exp K) := by
  have hp := weight_pos hk
  refine ⟨((exp_strict hk).smul (inv_pos.mpr hp)).nonneg.posSemidef,?_⟩
  rw [trace_smul,mass_of_exp hk,Complex.real_smul,← Complex.ofReal_mul,inv_mul_cancel₀ hp.ne',
    Complex.ofReal_one]

theorem exp_trace_le [Nonempty A] (hk : K.IsHermitian) (U : Op A) :
    ‖trace (exp K * U)‖ ≤ weight K * ‖U‖ := by
  have hb := (exp_state hk).trace_test U
  rwa [Matrix.smul_mul,trace_smul,norm_smul,Real.norm_of_nonneg (inv_pos.mpr (weight_pos hk)).le,
    inv_mul_le_iff₀ (weight_pos hk)] at hb

theorem pp_exp (hk : K.IsHermitian) (s : ℝ) :
    positivePower (exp K) s = exp (s • K) := by
  have hs : IsSelfAdjoint (s • K) := hk.smul (by simp [IsSelfAdjoint])
  unfold positivePower
  rw [← CFC.real_exp_eq_normedSpace_exp hk.isSelfAdjoint,
    ← CFC.real_exp_eq_normedSpace_exp hs,← cfc_smul_id (R := ℝ) s K,
    ← cfc_comp' (fun x : ℝ => x ^ s) Real.exp K
      (((Matrix.finite_real_spectrum (A := K)).image _).continuousOn _)
      Real.continuous_exp.continuousOn hk.isSelfAdjoint,
    ← cfc_comp' Real.exp (s • ·) K Real.continuous_exp.continuousOn
      (Houghton.spec_continuousOn _ _) hk.isSelfAdjoint]
  apply cfc_congr
  intro x _
  dsimp only
  rw [Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp,smul_eq_mul,mul_comm]

theorem exp_schatten (hk : K.IsHermitian) {t : ℝ} (ht : 0 < t) :
    sn (1/t) (exp (t • K)) = weight K ^ t := by
  have h := (exp_strict hk).nonneg.posSemidef
  rw [← pp_exp hk t]
  apply (Real.rpow_left_inj (nonneg _ _)
    (Real.rpow_nonneg (Complex.nonneg_iff.mp h.trace_nonneg).1 t) (one_div_pos.mpr ht).ne').mp
  rw [sn_trace_pos (one_div_pos.mpr ht) (pp_nonneg h ht.le),
    pp_mul h ht.le (one_div_pos.mpr ht).le,← Real.rpow_mul
      (Complex.nonneg_iff.mp h.trace_nonneg).1,
    one_div,mul_inv_cancel₀ ht.ne',pp_one h,Real.rpow_one]

end Schatten
end Barrier

