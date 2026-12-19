import Barrier.StripCosine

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

open Complex.HadamardThreeLines
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]


def vertical (d : ℝ) := {z : ℂ | z.re = d ∧ |z.im| ≤ 1}

theorem vertical_convex (d : ℝ) : Convex ℝ (vertical d) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨hxr,hxi⟩ := hx
  obtain ⟨hyr,hyi⟩ := hy
  constructor
  · simp only [Complex.add_re,Complex.smul_re,smul_eq_mul,hxr,hyr,← add_mul,hab,one_mul]
  simp only [Complex.add_im,Complex.smul_im,smul_eq_mul]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]
  exact (add_le_add (mul_le_of_le_one_right ha hxi) (mul_le_of_le_one_right hb hyi)).trans_eq hab

theorem vertical_ball {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1/4)
    {z : ℂ} (hz : z ∈ vertical d) {w : ℂ} (hw : w ∈ Metric.ball z (d/2)) :
    w.re ∈ Icc (0:ℝ) (1/2) ∧ |w.im| ≤ 2 := by
  rw [Metric.mem_ball,dist_eq_norm] at hw
  have hr := (Complex.abs_re_le_norm (w-z)).trans hw.le
  have hi := (Complex.abs_im_le_norm (w-z)).trans hw.le
  rw [Complex.sub_re,hz.1,abs_le] at hr
  rw [Complex.sub_im,abs_le] at hi
  have ht := abs_le.mp hz.2
  rw [abs_le]
  exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩

def StripGrowth (f : ℂ → Op A) (c : ℝ) :=
  Differentiable ℂ f ∧ BddAbove ((norm ∘ f) '' verticalClosedStrip 0 (1/2)) ∧
  ∀ z : ℂ, z.re = 0 ∨ z.re = 1/2 → ‖f z‖ ≤ Real.exp (c * Real.exp |z.im|)

theorem vertical_control {c d : ℝ} {f g : ℂ → Op A} (hf : StripGrowth f c) (hg : StripGrowth g c)
    (hi : ∀ z, g z * f z = 1) (hc : 0 < c) (hs : 8*c*Real.exp 2 ≤ 1/2)
    (hd : 0 < d) (hd' : d ≤ 1/4) {w : ℂ} (hw : w ∈ vertical 0) :
    ‖f (d+w)-f d‖ ≤ 6 * Real.sqrt (16*c*Real.exp 2) / (d/2) := by
  have hr : 0 < d/2 := by positivity
  have ht (z : ℂ) (hz : z ∈ vertical d) :
      ‖deriv f z‖ ≤ 6 * Real.sqrt (16*c*Real.exp 2) / (d/2) := by
    refine TwoD.B.matrix_deriv hf.1 hr (by positivity) ?_ (hi z) ?_
    · intro v hv
      have ha := vertical_ball hd hd' hz hv
      exact strip_square hf.1 hf.2.1 hc.le hf.2.2 ha.1 ha.2 hs
    have ha := vertical_ball hd hd' hz (Metric.mem_ball_self hr)
    exact strip_square hg.1 hg.2.1 hc.le hg.2.2 ha.1 ha.2 hs
  have hx : (d:ℂ) ∈ vertical d := ⟨rfl,by simp⟩
  have hy : ↑d+w ∈ vertical d := by
    simp [vertical,hw.1,hw.2]
  have hb := (vertical_convex d).norm_image_sub_le_of_norm_deriv_le (fun z _ => hf.1 z) ht hx hy
  rw [add_sub_cancel_left] at hb
  have hw' : ‖w‖ ≤ 1 := by
    rw [← Complex.re_add_im w,hw.1,Complex.ofReal_zero,zero_add,norm_mul,Complex.norm_I,
      mul_one,Complex.norm_real,Real.norm_eq_abs]
    exact hw.2
  exact hb.trans (mul_le_of_le_one_right (by positivity) hw')

end Schatten
end Barrier

