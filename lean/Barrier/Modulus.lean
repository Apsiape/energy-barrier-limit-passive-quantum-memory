import Barrier.Winter
import Barrier.Optimize
import Mathlib.Analysis.Complex.ExponentialBounds

noncomputable section
open Matrix TwoD Real
open scoped Classical ComplexOrder MatrixOrder Kronecker
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

theorem omegaD_mono {d s t : ℝ} (hd : 1 ≤ d) (hs : 0 ≤ s) (hst : s ≤ t) (ht1 : t ≤ 1) :
    omegaD d s ≤ omegaD d t := by
  have ht := hs.trans hst
  have hl := log_nonneg hd
  rcases hs.eq_or_lt with he|hp
  · rw [← he,omegaD,omegaD]
    have hb := binEntropy_nonneg (show 0 ≤ t/(1+t) by positivity)
      ((div_le_iff₀ (by linarith : 0 < 1+t)).mpr (by linarith))
    simp only [mul_zero,zero_mul,zero_div,binEntropy_zero,add_zero]
    positivity
  have htp := hp.trans_le hst
  have h₁ := log_le_sub_one_of_pos (show 0 < (1+s)/(1+t) by positivity)
  have h₂ := log_le_sub_one_of_pos (show 0 < t/s by positivity)
  rw [log_div (by positivity) (by positivity), le_sub_iff_add_le,le_div_iff₀ (by positivity)] at h₁
  rw [log_div (by positivity) (by positivity), le_sub_iff_add_le,le_div_iff₀ hp] at h₂
  have ha : 0 ≤ (t-s)*(log (1+s) - log t) :=
    mul_nonneg (sub_nonneg.mpr hst) (sub_nonneg.mpr (log_le_log htp (by linarith)))
  rw [omegaD_expand d hp,omegaD_expand d htp]
  linarith [mul_nonneg (sub_nonneg.mpr hst) hl]

theorem omegaD_sixteenth (d : ℝ) :
    omegaD d (1/16) ≤ log d / 8 + (1+log 17)/16 := by
  rw [omegaD_expand d (by norm_num : (0:ℝ) < 1/16)]
  have hl := log_le_sub_one_of_pos (show (0:ℝ) < 1+1/16 by norm_num)
  have he : log (1+1/16) - log (1/16) = log 17 := by
    rw [← log_div (by norm_num) (by norm_num)]
    norm_num
  linarith

def secretGap := (6*log 2 - (1+log 17))/8

theorem secretGap_pos : 0 < secretGap := by
  have hh : exp 1 * 17 < (2 : ℝ)^6 := by linarith [exp_one_lt_three]
  have ht := log_lt_log (by positivity) hh
  rw [log_mul (by positivity) (by positivity),log_exp,log_pow] at ht
  norm_num at ht
  unfold secretGap
  linarith

theorem secretGap_bound {k : ℕ} (hk : 1 ≤ k) :
    secretGap * k ≤ log (↑(2^k : ℕ)) - 2 * omegaD (↑(2^k : ℕ)) (1/16) := by
  have hp : 0 ≤ (1+log 17) * ((k : ℝ) - 1) :=
    mul_nonneg (by linarith [log_nonneg (by norm_num : (1 : ℝ) ≤ 17)])
      (sub_nonneg.mpr (by exact_mod_cast hk))
  have hl : log (↑(2^k : ℕ)) = k * log 2 := by rw [Nat.cast_pow,Nat.cast_ofNat,log_pow]
  unfold secretGap
  linarith [omegaD_sixteenth (↑(2^k : ℕ))]

end Barrier
