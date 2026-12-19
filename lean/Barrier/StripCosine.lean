import Barrier.StripEnds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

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


/- Cosine identity from LaneB/Majorant, DOI 10.5281/zenodo.25365332. -/
theorem cosine_parts (z : ℂ) :
    (Complex.cos z).re = Real.cos z.re * Real.cosh z.im ∧
    (Complex.cos z).im = -(Real.sin z.re * Real.sinh z.im) := by
  rw [Complex.cos_eq]
  rw [← Complex.ofReal_cos,← Complex.ofReal_sin,← Complex.ofReal_sinh,← Complex.ofReal_cosh]
  simp only [← Complex.ofReal_mul,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,mul_zero,mul_one,
    sub_zero,zero_sub,add_zero,and_self]


theorem cos_strip {z : ℂ} (hz : z.re ∈ Icc (0:ℝ) (1/2)) :
    Real.exp |z.im| ≤ 4*(Complex.cos z).re := by
  have hc : (1:ℝ)/2 ≤ Real.cos z.re := by
    rw [← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi hz.1
      (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three,hz.2])
  have ht : Real.exp |z.im| ≤ 2 * Real.cosh z.im := by
    rw [Real.cosh_eq]
    rcases le_total 0 z.im with h|h
    · rw [abs_of_nonneg h]; linarith [Real.exp_pos (-z.im)]
    rw [abs_of_nonpos h]; linarith [Real.exp_pos z.im]
  rw [(cosine_parts _).1]
  nlinarith [Real.cosh_pos z.im]

theorem strip_cosine {f : ℂ → E} (hf : Differentiable ℂ f)
    (hb : BddAbove ((norm ∘ f) '' verticalClosedStrip 0 (1/2)))
    {c : ℝ} (hc : 0 ≤ c)
    (he : ∀ z : ℂ, z.re = 0 ∨ z.re = 1/2 → ‖f z‖ ≤ Real.exp (c * Real.exp |z.im|))
    {z : ℂ} (hz : z.re ∈ Icc (0:ℝ) (1/2)) :
    ‖f z‖ ≤ Real.exp (4*c*(Complex.cos z).re) := by
  let D (z : ℂ) := Complex.exp (-((4*c:ℝ):ℂ) * Complex.cos z)
  let g (z : ℂ) := D z • f z
  have hg : Differentiable ℂ g := by unfold g D; fun_prop
  have hd (z : ℂ) : ‖g z‖ = ‖f z‖ / Real.exp (4*c*(Complex.cos z).re) := by
    have hx : ‖D z‖ = Real.exp (-(4*c)*(Complex.cos z).re) := by
      simp [D,Complex.norm_exp,Complex.mul_re]
    rw [show g z = D z • f z from rfl,norm_smul,hx,neg_mul,Real.exp_neg,div_eq_mul_inv,mul_comm]
  have ht (z : ℂ) (h : z.re ∈ Icc (0:ℝ) (1/2)) :
      c * Real.exp |z.im| ≤ 4*c*(Complex.cos z).re := by
    linarith [mul_le_mul_of_nonneg_left (cos_strip h) hc]
  have hB : BddAbove ((norm ∘ g) '' verticalClosedStrip 0 (1/2)) := by
    obtain ⟨B,hB⟩ := hb
    refine ⟨B,?_⟩
    rintro _ ⟨w,hw,rfl⟩
    rw [Function.comp_apply,hd]
    exact (div_le_self (norm_nonneg _)
      (Real.one_le_exp_iff.mpr ((mul_nonneg hc (Real.exp_pos _).le).trans (ht w hw)))).trans
      (hB ⟨w,hw,rfl⟩)
  have hE (w : ℂ) (hw : w.re = 0 ∨ w.re = 1/2) : ‖g w‖ ≤ 1 := by
    rw [hd,div_le_one (Real.exp_pos _)]
    exact (he w hw).trans (Real.exp_le_exp.mpr (ht w (by
      rcases hw with h|h <;> rw [h] <;> constructor <;> norm_num)))
  have hu := strip_max hg.diffContOnCl hB zero_lt_one hE hz
  rwa [hd,div_le_one (Real.exp_pos _)] at hu

theorem strip_square {f : ℂ → E} (hf : Differentiable ℂ f)
    (hb : BddAbove ((norm ∘ f) '' verticalClosedStrip 0 (1/2)))
    {c : ℝ} (hc : 0 ≤ c)
    (he : ∀ z : ℂ, z.re = 0 ∨ z.re = 1/2 → ‖f z‖ ≤ Real.exp (c * Real.exp |z.im|))
    {z : ℂ} (hz : z.re ∈ Icc (0:ℝ) (1/2)) (hi : |z.im| ≤ 2)
    (hs : 8*c*Real.exp 2 ≤ 1/2) : ‖f z‖^2 ≤ 1 + 16*c*Real.exp 2 := by
  have hh : Real.cosh z.im ≤ Real.exp 2 := by
    rw [Real.cosh_eq]
    rw [abs_le] at hi
    linarith [Real.exp_le_exp.mpr hi.2,Real.exp_le_exp.mpr (by linarith : -z.im ≤ 2)]
  have hu := strip_cosine hf hb hc he hz
  apply (pow_le_pow_left₀ (norm_nonneg _) hu 2).trans
  rw [← Real.exp_nat_mul,Nat.cast_ofNat,(cosine_parts _).1]
  have hl := (mul_le_of_le_one_left (Real.cosh_pos z.im).le (Real.cos_le_one z.re)).trans hh
  apply le_trans (b := Real.exp (8*c*Real.exp 2))
  · rw [Real.exp_le_exp]; linarith [mul_le_mul_of_nonneg_left hl hc]
  linarith [exp_small (by positivity) hs]

end Schatten
end Barrier

