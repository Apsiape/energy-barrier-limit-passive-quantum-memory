import Barrier.KimGibbs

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


theorem quadratic (t : ℝ) : t^2 ≤ 2*(Real.cosh t-1) := by
  have ht : 0 ≤ |t|/2 := by positivity
  have he := pow_le_pow_left₀ ht (Real.self_le_sinh_iff.mpr ht) 2
  have hh := Real.cosh_two_mul (|t|/2)
  rw [mul_div_cancel₀ _ (by norm_num),Real.cosh_abs,Real.cosh_sq] at hh
  nlinarith [sq_abs t]

theorem large_exp {t : ℝ} (ht : 1 ≤ |t|) :
    Real.exp |t| ≤ 6*(Real.cosh t-1) := by
  have hi : Real.exp |t| ≤ 2*Real.cosh t := by
    rw [← Real.cosh_abs t,Real.cosh_eq]
    linarith [Real.exp_pos (-|t|)]
  nlinarith [quadratic t,sq_abs t]

def decay (a v : ℝ) := a/(2*(v+1))

theorem decay_pos {a v : ℝ} (ha : 0 < a) (hv : 0 ≤ v) : 0 < decay a v := by
  unfold decay
  positivity

def factor (C D v : ℝ) := 2*C*Real.exp v + 6*D

theorem envelope {C D a v d : ℝ} (hc : 0 ≤ C) (hb : 0 ≤ D) (ha : 0 ≤ a) (hv : 0 ≤ v)
    (hd : 0 ≤ d) (t : ℝ) :
    min (C*t^2*Real.exp (v*|t| -a*d)) D ≤
      factor C D v * Real.exp (-decay a v*d) * (Real.cosh t-1) := by
  have hq := quadratic t
  have hp : 0 ≤ Real.cosh t-1 := by nlinarith [sq_nonneg t]
  have he : decay a v*d ≤ a*d/2 := by
    rw [decay,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [mul_nonneg (mul_nonneg ha hd) hv]
  by_cases h : v*|t| ≤ v + a*d/2
  · apply (min_le_left _ _).trans
    have hl : v*|t| -a*d ≤ v + -decay a v*d := by linarith
    apply (mul_le_mul (mul_le_mul_of_nonneg_left hq hc) (Real.exp_le_exp.mpr hl)
      (Real.exp_pos _).le (by positivity)).trans
    rw [Real.exp_add, factor]
    apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity : (0:ℝ) ≤ 6*D)) (Real.exp_pos _).le) hp)
    exact le_of_eq (by ring)
  have ht : 1 ≤ |t| := by nlinarith [mul_nonneg ha hd]
  have hl : decay a v*d ≤ |t| := by
    rw [decay,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    nlinarith
  have hk : 1 ≤ Real.exp (-decay a v*d) * (6*(Real.cosh t-1)) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (large_exp ht) (Real.exp_pos _).le)
    rw [← Real.exp_add,Real.one_le_exp_iff,neg_mul]
    linarith
  apply (min_le_right _ _).trans
  apply (le_mul_of_one_le_right hb hk).trans
  unfold factor
  apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left (by positivity : (0:ℝ) ≤ 2*C*Real.exp v)) (Real.exp_pos _).le) hp)
  exact le_of_eq (by ring)

end Kim
end Barrier

