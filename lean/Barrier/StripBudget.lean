import Barrier.StripChoice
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


theorem choose_scale (hp : 10 ≤ p)
    (ha : 0 ≤ a) (ht : 16*p*Real.exp (-a)*Real.exp 2 ≤ trial p) :
    Scale p a (trial p) (1/(16*p)) (margin p) := by
  obtain ⟨hx,_,hr,hx'⟩ := trial_le hp
  have hu : 0 < p := by linarith
  have hv : 1/(16*p) ≤ 1/2 := by
    apply one_div_le_one_div_of_le (by norm_num)
    linarith
  have he := (Real.one_le_exp_iff.mpr (by norm_num : (0:ℝ) ≤ 2))
  have ht' : 16*p*Real.exp (-a) ≤ trial p :=
    (le_mul_of_one_le_right (by positivity) he).trans ht
  have hi := Real.log_le_sub_one_of_pos hu
  have hj := Real.log_nonneg (show 1 ≤ p by linarith)
  have hs : p+1+1/4-margin p ≤ 4*p := by unfold margin; linarith
  have rad (y : ℝ) (hy : y ≤ 4*p) : 2*(1/(16*p))*y ≤ 1 := by
    rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith
  have tail (y : ℝ) (hy : y ≤ 4*p) : 4*(y*Real.exp (-a))*Real.exp 2 ≤ 1 := by
    have hl := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hy
      (Real.exp_pos (-a)).le) (Real.exp_pos 2).le
    linarith
  refine ⟨ha,hx,hr,⟨by linarith,by positivity,hv,rad _ (by linarith),tail _ (by linarith)⟩,
    ⟨by unfold margin; linarith,by positivity,hv,rad _ hs,tail _ (by linarith)⟩,
    slope_margin hp,?_,?_⟩
  · linarith [mul_le_mul_of_nonneg_right (show p-trial p ≤ 4*p by linarith) (Real.exp_pos (-a)).le]
  · apply le_trans (b := trial p * (4*Real.exp 8 / (1/(16*p))^2))
    · gcongr
      linarith
    · unfold trial
      exact le_of_eq (by field_simp; ring)


end Barrier.Multi


