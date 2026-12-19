import Barrier.StripScale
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

theorem logarithmic (h : Growth F p) (g : Growth G p) (hs : Scale p a x r b)
    (hm : |-(x*(q+5))| ≤ 1) (hq : x*(q+5)^2 ≤ 1)
    (ho : G 0 = 1) (hd : -q-1 ≤ (deriv G 0).re)
    (he : ∀ t : ℝ, |t| ≤ a → ‖F (t*Complex.I)-G (t*Complex.I)‖ ≤ y ∧
      ‖G (t*Complex.I)‖ ≤ (mass a)⁻¹ * (Real.exp (t^2) * (1+c)))
    (hc : (mass a)⁻¹ * (1+c)+y ≤ 1+x) (hy : y ≤ x) (hb : y ≤ Real.exp b)
    (h₁ : ∀ w : ℂ, w.re = 1/2 → ‖F w‖ ≤ Real.exp u) :
    -q/2 - 4 ≤ u := by
  have hx := (he 0 (by simpa using hs.width)).1
  rw [Complex.ofReal_zero,zero_mul] at hx
  have h₀ (t : ℝ) (ht : |t| ≤ a) : ‖F (t*Complex.I)‖ ≤ Real.exp (x+t^2) := by
    obtain ⟨hF,hG⟩ := he t ht
    rw [mul_left_comm] at hG
    exact near_sum hG hF ((norm_nonneg _).trans hx) hc
  apply log_point h h₀ h₁ hs.point (hs.inside.le.trans hs.region.half) hs.region.top hs.tail
  apply lower_estimate h g hs hm hq ho hd h₀ _ (hx.trans hy)
  intro t ht
  exact (he t ht).1.trans (hb.trans (Real.exp_le_exp.mpr
    (le_add_of_nonneg_right (sq_nonneg _))))

theorem near_constant (ha : 0 ≤ a) (hx : 0 < x) (hx' : x ≤ 1)
    (hk : tailCost a ≤ x/8) (hc : c ≤ x/8) (hy : y ≤ x/8) :
    0 < mass a ∧ (mass a)⁻¹ * (1+c) + y ≤ 1+x := by
  have h := mass_lower ha
  have hm : 0 < mass a := by linarith
  refine ⟨hm,?_⟩
  rw [← le_sub_iff_add_le,inv_mul_le_iff₀ hm]
  nlinarith [mul_le_mul_of_nonneg_right (by linarith : 1-x/8 ≤ mass a)
    (by linarith : 0 ≤ 1+x-y),mul_le_mul_of_nonneg_left hy
    (by linarith : 0 ≤ 1-x/8)]


end Barrier.Multi


