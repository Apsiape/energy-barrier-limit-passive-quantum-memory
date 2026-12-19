import Barrier.StripPole

noncomputable section
open Set Filter Topology MeasureTheory
open scoped Real Interval
namespace Barrier.Strip

def line (a t : ℝ) : ℂ := a + t * Complex.I

theorem line_re (a t : ℝ) : (line a t).re = a := by simp [line]
theorem line_im (a t : ℝ) : (line a t).im = t := by simp [line]
theorem line_mem {a : ℝ} (ha : a ∈ Icc (0:ℝ) (1/2)) (t : ℝ) : line a t ∈ band := by
  simpa [band,line_re] using ha

theorem line_mul (a t : ℝ) :
    (π:ℂ)*line a t = ((π*a:ℝ):ℂ) + ((π*t:ℝ):ℂ) * Complex.I := by
  simp [line,mul_add,mul_assoc]

theorem left_values (t : ℝ) :
    s (line 0 t) = (Real.sinh (π*t):ℂ)*Complex.I ∧
    c (line 0 t) = (Real.cosh (π*t):ℂ) := by
  simp only [s,c,line_mul,Complex.sin_add_mul_I,Complex.cos_add_mul_I]
  simp

theorem right_values (t : ℝ) :
    s (line (1/2) t) = (Real.cosh (π*t):ℂ) ∧
    c (line (1/2) t) = -(Real.sinh (π*t):ℂ)*Complex.I := by
  simp only [s,c,line_mul,Complex.sin_add_mul_I,Complex.cos_add_mul_I]
  rw [mul_one_div,Complex.ofReal_div,Complex.ofReal_ofNat,Complex.sin_pi_div_two,Complex.cos_pi_div_two]
  simp

variable {f : ℂ → ℂ} {x : ℝ}

theorem left_regular (h0 : f 0 = 1) (hd : HasDerivAt f (-(x:ℂ)) 0)
    (hl : ∀ z : ℂ, z.re = 0 → (f z).re ≤ 1) {t : ℝ} (ht : t ≠ 0) :
    (regular f x (line 0 t)).re ≤ 0 := by
  have hn : line 0 t ≠ 0 := fun h => ht (by rw [← line_im 0 t,h]; rfl)
  rw [regular_eq h0 hd (line_mem (by norm_num) t) hn,(left_values t).1,(left_values t).2,
    mul_pow,Complex.I_sq,mul_neg_one,div_neg,← Complex.ofReal_pow,
    ← div_div,Complex.div_I]
  simp only [Complex.sub_re,Complex.neg_re,Complex.div_ofReal_re,Complex.one_re,
    Complex.re_ofReal_mul,Complex.mul_I_re,Complex.div_ofReal_im,Complex.ofReal_im]
  have hu := hl (line 0 t) (line_re _ _)
  simpa using neg_nonpos.mpr (div_nonneg (sub_nonneg.mpr hu) (sq_nonneg (Real.sinh (π*t))))

theorem right_regular (h0 : f 0 = 1) (hd : HasDerivAt f (-(x:ℂ)) 0) (t : ℝ) :
    (regular f x (line (1/2) t)).re =
      (1 - (f (line (1/2) t)).re) / Real.cosh (π*t)^2 := by
  have hn : line (1/2) t ≠ 0 := fun h => by
    have := line_re (1/2) t
    rw [h,Complex.zero_re] at this
    norm_num at this
  rw [regular_eq h0 hd (line_mem (by norm_num) t) hn,(right_values t).1,(right_values t).2,
    ← Complex.ofReal_pow]
  simp only [Complex.sub_re,Complex.div_ofReal_re,Complex.one_re,Complex.re_ofReal_mul,
    Complex.mul_I_re,Complex.neg_im,Complex.ofReal_im]
  simp

end Barrier.Strip

