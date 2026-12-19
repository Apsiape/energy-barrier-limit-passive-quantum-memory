import Barrier.StripTaylor
noncomputable section
open Matrix TwoD TwoD.B Set MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier.Multi
open SquareTrace Schatten
set_option linter.unusedSectionVars false
variable {A B D : Type} [Fintype A] [Fintype B] [Fintype D]
  [DecidableEq A] [DecidableEq B] [DecidableEq D]
variable {ρ σ τ X Y T U V : Op A} {a b c u v s t p q r : ℝ}
variable {f g : ℝ → Op A}

open Complex.HadamardThreeLines Metric
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {φ ψ : ℂ → E} {z : ℂ} {x y : ℝ}


variable {F G : ℂ → ℂ}

theorem lower_point (hx : 0 < x) (hm : |-(x*(p+5))| ≤ 1)
    (hs : x*(p+5)^2 ≤ 1)
    (ho : ‖F 0 - 1‖ ≤ x) (hd : -p-2 ≤ (deriv F 0).re)
    (ht : ‖F x - F 0 - (x:ℂ) • deriv F 0‖ ≤ x) :
    Real.exp (-(x*(p+5))) ≤ ‖F x‖ := by
  have h₁ := (abs_le.mp ((Complex.abs_re_le_norm _).trans ho)).1
  have h₂ := (abs_le.mp ((Complex.abs_re_le_norm _).trans ht)).1
  simp only [Complex.sub_re,Complex.one_re,smul_eq_mul,Complex.re_ofReal_mul] at h₁ h₂
  have he := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le hm)).2
  apply le_trans _ (Complex.re_le_norm _)
  nlinarith only [he,h₁,h₂,mul_le_mul_of_nonneg_left hd hx.le,
    mul_le_mul_of_nonneg_left hs hx.le]

theorem log_point (h : Growth F p) (h₀ : ∀ t : ℝ, |t| ≤ a →
      ‖F (t*Complex.I)‖ ≤ Real.exp (x+t^2))
    (h₁ : ∀ w : ℂ, w.re = 1/2 → ‖F w‖ ≤ Real.exp r)
    (hx : 0 < x) (hx' : x ≤ 1/2) (hp : x ≤ p)
    (ht : 4*((p-x)*Real.exp (-a)) ≤ x)
    (hl : Real.exp (-(x*(q+5))) ≤ ‖F x‖) :
    -q/2 - 4 ≤ r := by
  have he := (Real.exp_le_exp.mp (hl.trans
    (quadratic h hp h₀ h₁ (z := (x:ℂ)) ⟨hx.le,hx'⟩)))
  rw [tax,Complex.ofReal_re,Complex.ofReal_im,(cosine_parts _).1,Complex.ofReal_re,
    Complex.ofReal_im,Real.cosh_zero,mul_one] at he
  have hh := (mul_le_of_le_one_right
    (show 0 ≤ 4*((p-x)*Real.exp (-a)) by have := sub_nonneg.mpr hp; positivity)
    (Real.cos_le_one x)).trans ht
  apply le_of_mul_le_mul_left _ hx
  nlinarith


end Barrier.Multi


