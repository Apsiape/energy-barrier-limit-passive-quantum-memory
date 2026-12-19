import Barrier.SpatialComparison

noncomputable section
open Matrix TwoD Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]

open scoped ComplexConjugate
open SquareTrace
namespace Kim
variable {ρ : Op (A × S × B)}


def damp (c : ℝ) (z : ℂ) :=
  Complex.exp (- (c:ℂ) * (Complex.cos z - 1 + 2*z))

theorem damp_deriv (c : ℝ) : HasDerivAt (damp c) (-2*c) 0 := by
  have hh := (((Complex.hasDerivAt_cos 0).sub_const 1).add
    ((hasDerivAt_id' (0:ℂ)).const_mul 2)).const_mul (-(c:ℂ))
  convert! hh.cexp using 1
  simp
  ring

theorem damp_norm (c : ℝ) (z : ℂ) :
    ‖damp c z‖ = Real.exp (-(c*((Complex.cos z).re - 1 + 2*z.re))) := by
  simp [damp,Complex.norm_exp,Complex.mul_re]

/-- A quadratic zero at the origin and exponential growth at infinity.
This version of the strip argument is tailored to the distance sum. -/
theorem strip {f : ℂ → ℂ} {x c : ℝ} (hc : 0 ≤ c) (hd : Differentiable ℂ f)
    (hf : f 0 = 1) (hs : HasDerivAt f (x:ℂ) 0)
    (hb : ∃ b : ℝ, ∀ z : ℂ, z.re ∈ Icc (0:ℝ) (1/2) → ‖f z‖ ≤ b)
    (hl : ∀ z : ℂ, z.re = 0 → ‖f z‖ ≤ Real.exp (c*(Real.cosh z.im - 1)))
    (hr : ∀ z : ℂ, z.re = 1/2 → ‖f z‖ ≤ 1) : x ≤ 2*c := by
  let g (z : ℂ) := 1 - damp c z * f z
  have hn (z : ℂ) (hz : z.re ∈ Icc (0:ℝ) (1/2)) : 0 ≤ (Complex.cos z).re := by
    linarith [Schatten.cos_strip hz,Real.exp_pos |z.im|]
  have hg (z : ℂ) (hz : z.re = 0 ∨ z.re = 1/2) : 0 ≤ (g z).re := by
    suffices ‖damp c z * f z‖ ≤ 1 by
      unfold g
      rw [Complex.sub_re,Complex.one_re]
      exact sub_nonneg.mpr ((Complex.re_le_norm _).trans this)
    rw [norm_mul,damp_norm,Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _),mul_one]
    rcases hz with he|he
    · simpa [(Schatten.cosine_parts _).1,he] using hl z he
    apply (hr z he).trans
    apply Real.one_le_exp_iff.mpr
    apply mul_nonneg hc
    linarith [hn z (by rw [he]; constructor <;> norm_num)]
  have h0 : g 0 = 0 := by simp [g,damp,hf]
  have h₁ : HasDerivAt g ((2*c-x:ℝ):ℂ) 0 := by
    convert! ((damp_deriv c).mul hs).const_sub 1 using 1
    simp [hf,damp]
    ring
  have h₂ : HasDerivAt (fun t : ℝ => (g t).re) (2*c-x) 0 := by
    simpa using (show HasDerivAt g ((2*c-x:ℝ):ℂ) (↑(0:ℝ)) by simpa using h₁).real_of_complex
  obtain ⟨b,hb⟩ := hb
  have hB (z : ℂ) (hz : z.re ∈ Icc (0:ℝ) (1/2)) :
      -(Real.exp c*b) ≤ (g z).re := by
    have hh : ‖damp c z‖ ≤ Real.exp c := by
      rw [damp_norm,Real.exp_le_exp]
      nlinarith [mul_nonneg hc (hn z hz),mul_nonneg hc hz.1]
    have hu := (Complex.re_le_norm (damp c z * f z)).trans
      ((norm_mul_le _ _).trans (mul_le_mul hh (hb z hz) (norm_nonneg _) (Real.exp_pos _).le))
    change _ ≤ (1 - damp c z * f z).re
    rw [Complex.sub_re,Complex.one_re]
    linarith
  have hdiff : Differentiable ℂ g := by unfold g damp; fun_prop
  obtain ⟨t,_,ht⟩ := edge_minimum g hdiff (by rw [h0]; rfl) h₂ hB
    (fun z hz => hg z (.inl hz)) (fun z hz => hg z (.inr hz))
  exact sub_nonneg.mp ((hg _ (.inr (show (edgePoint t).re = 1/2 from rfl))).trans ht)

end Kim
end Barrier

