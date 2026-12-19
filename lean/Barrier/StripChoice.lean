import Barrier.StripLog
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


def trial (p : ℝ) := 1 / (1024 * Real.exp 8 * p^2)

def margin (p : ℝ) := -8 - Real.log p

theorem margin_exp (hp : 10 ≤ p) :
    Real.exp (margin p) = 1 / (Real.exp 8 * p) := by
  rw [margin,Real.exp_sub,Real.exp_neg,Real.exp_log (by linarith)]
  ring

theorem trial_le (hp : 10 ≤ p) :
    0 < trial p ∧ trial p ≤ Real.exp (margin p) ∧
    trial p < 1/(16*p) ∧ trial p*p^2 ≤ 1 := by
  have hp' : 0 < p := by linarith
  have he := Real.one_le_exp_iff.mpr (by norm_num : (0:ℝ) ≤ 8)
  have hh : p ≤ p^2 := by nlinarith
  have h : p ≤ Real.exp 8*p^2 := hh.trans (le_mul_of_one_le_left (sq_nonneg _) he)
  rw [margin_exp hp,trial]
  refine ⟨by positivity,one_div_le_one_div_of_le (by positivity) ?_,
    one_div_lt_one_div_of_lt (by positivity) ?_,?_⟩
  · rw [mul_assoc]
    linarith [mul_le_mul_of_nonneg_left hh (Real.exp_pos 8).le]
  · linarith
  · rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right he (sq_nonneg p)]

theorem slope_margin (hp : 10 ≤ p) :
    Real.exp (margin p+3) / (1/(16*p)) ≤ 1 := by
  have h : 0 < p := by linarith
  have he : 16 ≤ Real.exp 5 := by
    have h₁ : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    have h₂ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) h₁ 5
    rw [← Real.exp_nat_mul] at h₂
    norm_num at h₂
    linarith
  rw [div_le_iff₀ (by positivity),one_mul,margin,show -8 - Real.log p + 3 = -(5+Real.log p) by ring,
    Real.exp_neg,Real.exp_add,Real.exp_log h,← one_div]
  exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right he h.le)


end Barrier.Multi


