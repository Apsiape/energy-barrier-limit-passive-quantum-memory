import Barrier.FarEvolution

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

open scoped ComplexConjugate
open TwoD.B
variable {d : Sites S} {P U : Finset S} {s : ℝ}


theorem localPath_diff (B K D : Op A) (s : ℝ) (X : Op A) :
    Differentiable ℂ (localPath B K D s X) := by
  have hh (K : Op A) : Differentiable ℂ (flow K) :=
    fun z => (hasDerivAt_exp_smul_const K z).differentiableAt
  unfold localPath cKick
  fun_prop

theorem quad_bound (L X R : Op A) {a b c : ℝ} (ha : ‖L‖ ≤ a)
    (hb : ‖X‖ ≤ b) (hc : ‖R‖ ≤ c) : ‖L*X*R‖ ≤ a*b*c := by
  have hn := (norm_nonneg _).trans ha
  have hm := (norm_nonneg _).trans hb
  exact (norm_mul_le _ _).trans (mul_le_mul
    ((norm_mul_le _ _).trans (mul_le_mul ha hb (norm_nonneg _) hn)) hc
    (norm_nonneg _) (mul_nonneg hn hm))

theorem cKick_size [Nonempty A] {K : Op A} (hk : K.IsHermitian)
    (X : Op A) (z : ℂ) {r : ℝ} (hr : |z.re| ≤ r) :
    ‖cKick K z X‖ ≤ Real.exp (r*‖K‖) * ‖X‖ * Real.exp (r*‖K‖) := by
  have hh (u : ℂ) (h : |u.re| ≤ r) : ‖flow K u‖ ≤ Real.exp (r*‖K‖) := by
    have he := flow_add K u.re (u.im * Complex.I)
    rw [Complex.re_add_im] at he
    rw [he,flow_real]
    apply (norm_mul_le _ _).trans
    apply (mul_le_of_le_one_right (norm_nonneg _) ((flow_strip hk).left _ (by simp))).trans
    apply (herm_exp_bound (hk.smul (show IsSelfAdjoint (- -u.re) by simp [IsSelfAdjoint]))).trans
    rw [Real.exp_le_exp,norm_smul,neg_neg,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right h (norm_nonneg _)
  exact quad_bound _ _ _ (hh z hr) le_rfl (hh (-z) (by simpa using hr))

theorem localPath_bdd [Nonempty A] (B K : Op A) {D : Op A} (hd : D.IsHermitian)
    (s : ℝ) (X : Op A) :
    BddAbove ((norm ∘ localPath B K D s X) '' verticalClosedStrip 0 (1/2)) := by
  let q := Real.exp (|s| * ‖D‖)
  let r := ‖flow K s‖ * (q * ‖X‖ * q) * ‖flow K (-(s:ℂ))‖
  let c := Real.exp ((1/2)*‖QIT.mlog B‖)
  refine ⟨c*r*c,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  change z.re ∈ Icc (0:ℝ) (1/2) at hz
  have hh : |((2*z-1)*s).re| ≤ |s| := by
    simp [Complex.mul_re]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr ⟨by linarith [hz.1],by linarith [hz.2]⟩)
  have ht := cKick_size hd X _ hh
  have hu := quad_bound (flow K s) _ (flow K (-(s:ℂ))) le_rfl ht le_rfl
  have hv := cKick_size (log_herm B) (cKick K s (cKick D ((2*z-1)*s) X)) z
    (show |z.re| ≤ 1/2 by rw [abs_of_nonneg hz.1]; exact hz.2)
  apply hv.trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu (Real.exp_pos _).le)
    (Real.exp_pos _).le

end Schatten
end Barrier

