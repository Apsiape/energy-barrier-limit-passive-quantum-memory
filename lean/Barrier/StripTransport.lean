import Barrier.StripVertical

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


theorem strip_growth {f : ℂ → Op A} (hf : Differentiable ℂ f)
    (hb : BddAbove ((norm ∘ f) '' verticalClosedStrip 0 (1/2)))
    {w M ε : ℝ} (_hw : 0 ≤ w) (hm : 0 ≤ M) (he : 0 ≤ ε)
    (h₁ : ∀ z : ℂ, z.re = 1/2 → ‖f z‖ ≤ 1)
    (h₀ : ∀ z : ℂ, z.re = 0 → ‖f z‖ ≤ Real.exp M)
    (hl : ∀ z : ℂ, z.re = 0 → |z.im| ≤ w → ‖f z‖ ≤ 1+ε) :
    StripGrowth f (ε + M * Real.exp (-w)) := by
  refine ⟨hf,hb,?_⟩
  intro z hz
  have h := Real.one_le_exp_iff.mpr (abs_nonneg z.im)
  have hn : 0 ≤ M * Real.exp (-w) := by positivity
  rcases hz with hz|hz
  · rcases le_total |z.im| w with ht|ht
    · apply (hl z hz ht).trans
      apply le_trans _ (Real.add_one_le_exp _)
      linarith [mul_le_mul_of_nonneg_left h (add_nonneg he hn)]
    apply (h₀ z hz).trans
    apply Real.exp_le_exp.mpr
    rw [add_mul,mul_assoc,← Real.exp_add]
    exact le_add_of_nonneg_of_le (by positivity) (le_mul_of_one_le_right hm
      (Real.one_le_exp_iff.mpr (by linarith)))
  exact (h₁ z hz).trans (Real.one_le_exp_iff.mpr (by positivity))

/-- Transfer an exponentially small defect of unitarity into an estimate along
the boundary of the strip. Only fourth-root accuracy is needed here. -/
theorem strip_transport {f g : ℂ → Op A} {c C d : ℝ}
    (hf : StripGrowth f c) (hg : StripGrowth g c) (hi : ∀ z, g z * f z = 1)
    (hc : 0 < c) (hC : 0 < C)
    (he : ∀ z : ℂ, z.re = 0 ∨ z.re = 1/2 → ‖f z‖ ≤ C)
    (hl : ∀ w ∈ vertical 0, ∀ z : ℂ, z.re = 0 → ‖f z-f w‖ ≤ C * ‖z-w‖)
    (hd : 0 < d) (hd' : d ≤ 1/4) (hs : 16*c*Real.exp 2 ≤ d^4)
    {w : ℂ} (hw : w ∈ vertical 0) :
    ‖f w - f 0‖ ≤ (16*C+12)*d := by
  have hd'' : d ≤ 1/2 := by linarith
  have h₁ := strip_end hf.1 hf.2.1 hC he hw.1 (hl w hw) hd hd''
  have h₀ := strip_end hf.1 hf.2.1 hC he (w := 0) rfl (hl 0 ⟨rfl,by simp⟩) hd hd''
  rw [add_zero] at h₀
  have hu : 8*c*Real.exp 2 ≤ 1/2 := by
    have hh := pow_le_pow_left₀ hd.le hd' 4
    linarith
  have ht := vertical_control hf hg hi hc hu hd hd' hw
  have hb : 6 * Real.sqrt (16*c*Real.exp 2) / (d/2) ≤ 12*d := by
    rw [div_le_iff₀ (by positivity)]
    have hh := Real.sqrt_le_sqrt hs
    rw [show d^4 = (d^2)^2 by ring,Real.sqrt_sq (sq_nonneg _)] at hh
    linarith
  rw [norm_sub_rev] at h₁
  have ha := norm_sub_le_norm_sub_add_norm_sub (f w) (f (d+w)) (f 0)
  have hh := norm_sub_le_norm_sub_add_norm_sub (f (d+w)) (f d) (f 0)
  linarith

end Schatten
end Barrier

