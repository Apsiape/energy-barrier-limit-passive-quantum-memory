import Mathlib.Analysis.Real.Pi.Bounds
import Barrier.StripBoundary

noncomputable section
open Set Filter Topology MeasureTheory
open scoped Real Interval
namespace Barrier.Strip

theorem sin_lower (z : ℂ) : |z.im| ≤ 2 * ‖Complex.sin z‖ := by
  have h := abs_norm_sub_norm_le (Complex.exp (-z * Complex.I)) (Complex.exp (z * Complex.I))
  rw [Complex.norm_exp,Complex.norm_exp,Complex.mul_I_re,Complex.neg_im,neg_neg,Complex.mul_I_re] at h
  rw [Complex.sin,norm_div,norm_mul,Complex.norm_I,mul_one,show ‖(2:ℂ)‖ = 2 by norm_num,
    mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  apply le_trans _ h
  rcases le_total 0 z.im with hp|hp
  · rw [abs_of_nonneg hp]
    apply le_trans _ (le_abs_self _)
    linarith [Real.add_one_le_exp z.im,Real.exp_le_one_iff.mpr (neg_nonpos.mpr hp)]
  · rw [abs_of_nonpos hp]
    apply le_trans _ (neg_le_abs _)
    linarith [Real.add_one_le_exp (-z.im),Real.exp_le_one_iff.mpr hp]

theorem cot_bound (z : ℂ) (hn : 1 ≤ ‖s z‖) : ‖c z / s z‖ ≤ 2 := by
  have he : c z ^ 2 = 1 - s z ^ 2 := eq_sub_of_add_eq' (Complex.sin_sq_add_cos_sq (π*z))
  have ht := norm_sub_le (1:ℂ) (s z ^ 2)
  rw [← he,norm_pow,norm_one,norm_pow] at ht
  rw [norm_div,div_le_iff₀ (by linarith : 0 < ‖s z‖)]
  nlinarith [norm_nonneg (c z)]

theorem horizontal {f : ℂ → ℂ} {x b : ℝ} (h0 : f 0 = 1) (hd : HasDerivAt f (-(x:ℂ)) 0)
    (hb : ∀ z ∈ band, ‖f z‖ ≤ b) (hx : 0 ≤ x) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ a t : ℝ, a ∈ Icc (0:ℝ) (1/2) → |t| = T →
      ‖regular f x (line a t)‖ ≤ ε + 2 * (x/π) := by
  let T := max 1 ((1+b)/ε)
  have ht : 1 ≤ T := le_max_left _ _
  refine ⟨T,ht,?_⟩
  intro a t ha he
  let z := line a t
  have hz : z ∈ band := line_mem ha t
  have hn : z ≠ 0 := fun h => by
    have : |z.im| = T := by rw [line_im,he]
    rw [h,Complex.zero_im,abs_zero] at this
    linarith
  have hp : T ≤ ‖s z‖ := by
    have h := sin_lower (π*z)
    rw [Complex.im_ofReal_mul,abs_mul,abs_of_pos Real.pi_pos,line_im,he] at h
    change T ≤ ‖Complex.sin (π*z)‖
    nlinarith [Real.pi_gt_three]
  have hp' := ht.trans hp
  have hl : (1+b)/ε ≤ ‖s z‖ ^ 2 :=
    ((le_max_right _ _).trans hp).trans (by nlinarith)
  have hm : ‖(1 - f z)/s z^2‖ ≤ ε := by
    rw [norm_div,norm_pow,div_le_iff₀ (by nlinarith : 0 < ‖s z‖ ^ 2)]
    apply (norm_sub_le _ _).trans
    rw [norm_one]
    linarith [hb z hz,(div_le_iff₀ hε).mp hl]
  rw [regular_eq h0 hd hz hn]
  apply (norm_sub_le _ _).trans
  apply add_le_add hm
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ x/π),
    mul_comm 2]
  exact mul_le_mul_of_nonneg_left (cot_bound z hp') (by positivity)

end Barrier.Strip

