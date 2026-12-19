import Barrier.ArmProduct

noncomputable section
open Matrix TwoD Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]


namespace DoubleCut
variable {C D : Type} [Fintype C] [Fintype D] [DecidableEq C] [DecidableEq D]

theorem rate {d v : ℝ} (hd : 0 ≤ d) (hv : 0 ≤ v) (h1 : v ≤ 1) :
    omegaD (Real.exp (2*d)) v ≤ 6*(1+d)*v^(3/4:ℝ) := by
  rcases hv.eq_or_lt with rfl|hp
  · simp [omegaD]
  apply (omegaD_le _ hp h1 (show -(-Real.log v) ≤ Real.log v by simp)).trans
  rw [Real.log_exp]
  have ht := Real.rpow_pos_of_pos hp (1/4 : ℝ)
  have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr ht)
  rw [Real.log_inv,Real.log_rpow hp] at hl
  have hz := mul_le_mul_of_nonneg_left hl ht.le
  rw [mul_sub,mul_inv_cancel₀ ht.ne'] at hz
  have h := Real.rpow_le_one hp.le h1 (by norm_num : (0:ℝ) ≤ 1/4)
  have he : v = v^(1/4:ℝ) * v^(3/4:ℝ) := by
    rw [← Real.rpow_add hp,show (1/4:ℝ)+3/4 = 1 by norm_num,Real.rpow_one]
  calc
    _ = v^(1/4:ℝ) * (2 * (1 + 2*d) + -Real.log v) * v^(3/4:ℝ) := by
      rw [mul_right_comm,← he]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)

variable {X Y : Op (A × S × B)}

theorem arm_bound (h : hsSq X = 1) (g : hsSq Y = 1) (hz : conditional (arm Y) = 0) :
    conditional (arm X) ≤
      6 * (1 + Real.log (Fintype.card A)) * hsSq (X-Y) ^ (3/8 : ℝ) := by
  have hx := arm_state h
  have hy := arm_state g
  have := hx.right.left.inhabited
  have ha := logDim_nonneg A
  have hb := conditional_continuity hx hy
  rw [hz,sub_zero,show ((Fintype.card (A × A)):ℝ) = Real.exp (2 * Real.log (Fintype.card A)) by
    rw [two_mul,Real.exp_add,Real.exp_log (by positivity),Fintype.card_prod,Nat.cast_mul]] at hb
  apply ((le_abs_self _).trans hb).trans
  apply (rate ha (variation_nonneg hx hy) (variation_le_one hx hy)).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (Real.rpow_le_rpow (variation_nonneg hx hy) (arm_variation h g)
    (by norm_num : (0:ℝ) ≤ 3/4)).trans_eq
  have hn : 0 ≤ hsSq (X-Y) := overlap_nonneg _
  rw [hs,Real.sqrt_eq_rpow,← Real.rpow_mul hn]
  norm_num

end DoubleCut
end Barrier

