import Barrier.StripBudget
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


theorem small_charge (hp : 10 ≤ p) (hq : |q+5| ≤ p) :
    |-(trial p*(q+5))| ≤ 1 ∧ trial p*(q+5)^2 ≤ 1 := by
  obtain ⟨hx,_,_,hx'⟩ := trial_le hp
  rw [abs_neg,abs_mul,abs_of_pos hx]
  constructor
  · exact (mul_le_mul_of_nonneg_left (hq.trans (by nlinarith : p ≤ p^2)) hx.le).trans hx'
  · have hh := pow_le_pow_left₀ (abs_nonneg _) hq 2
    rw [sq_abs] at hh
    exact (mul_le_mul_of_nonneg_left hh hx.le).trans hx'

variable {F G : ℂ → ℂ}

theorem reduction (h : Growth F p) (g : Growth G p)
    (hp : 10 ≤ p) (ha : 0 ≤ a) (ht : 16*p*Real.exp (-a)*Real.exp 2 ≤ trial p)
    (hk : tailCost a ≤ trial p/8) (hc : c ≤ trial p/8) (hy : y ≤ trial p/8)
    (hq : |q+5| ≤ p) (ho : G 0 = 1) (hd : -q-1 ≤ (deriv G 0).re)
    (he : ∀ t : ℝ, |t| ≤ a → ‖F (t*Complex.I)-G (t*Complex.I)‖ ≤ y ∧
      ‖G (t*Complex.I)‖ ≤ (mass a)⁻¹ * (Real.exp (t^2) * (1+c)))
    (h₁ : ∀ w : ℂ, w.re = 1/2 → ‖F w‖ ≤ Real.exp u) :
    -q/2 - 4 ≤ u := by
  have hs := choose_scale hp ha ht
  have hh := small_charge hp hq
  have h₀ := near_constant ha hs.point (by linarith [hs.inside,hs.region.half]) hk hc hy
  have hx : y ≤ trial p := by linarith [hs.point]
  exact logarithmic h g hs hh.1 hh.2 ho hd he h₀.2 hx (hx.trans (trial_le hp).2.1) h₁

theorem slope_comparison (h : Growth φ p) (g : Growth ψ p)
    (hp : 10 ≤ p) (ha : 0 ≤ a) (ht : 16*p*Real.exp (-a)*Real.exp 2 ≤ trial p)
    (he : ∀ t : ℝ, |t| ≤ a → ‖φ (t*Complex.I) - ψ (t*Complex.I)‖ ≤ trial p) :
    ‖deriv φ 0 - deriv ψ 0‖ ≤ 1 := by
  have hs := choose_scale hp ha ht
  rw [← deriv_sub (h.entire 0) (g.entire 0)]
  apply le_trans _ hs.slope
  apply small_deriv (h.sub g) hs.difference
  intro t ht'
  exact (he t ht').trans ((trial_le hp).2.1.trans (Real.exp_le_exp.mpr
    (le_add_of_nonneg_right (sq_nonneg _))))


end Barrier.Multi


