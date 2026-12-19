import Barrier.ExponentialWeight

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

open NormedSpace
variable {K L W T : Op A}

variable [Nonempty A]

theorem exp_insert (hk : K.IsHermitian) (hl : L.IsHermitian) (D U : Op A) (hu : ‖U‖ ≤ 1)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ‖trace (exp (t • K) * D * exp ((1-t) • L) * U)‖ ≤
      max (weight K) (weight L) * ‖D‖ := by
  have hm := weight_pos hk
  have hn := weight_pos hl
  rcases ht.1.eq_or_lt with h|h
  · subst t
    simp only [zero_smul,exp_zero,Matrix.one_mul,sub_zero,one_smul]
    rw [Matrix.mul_assoc,trace_mul_comm D,Matrix.mul_assoc]
    exact (exp_trace_le hl _).trans (mul_le_mul (le_max_right _ _)
      ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hu))
      (norm_nonneg _) (hm.le.trans (le_max_left _ _)))
  rcases ht.2.eq_or_lt with g|g
  · subst t
    simp only [one_smul,sub_self,zero_smul,exp_zero,Matrix.mul_one]
    rw [Matrix.mul_assoc]
    exact (exp_trace_le hk _).trans (mul_le_mul (le_max_left _ _)
      ((norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hu))
      (norm_nonneg _) (hm.le.trans (le_max_left _ _)))
  have hs := sub_pos.mpr g
  have hp : (1:ℝ) < 1/t := (one_lt_div h).mpr g
  have hq : (1:ℝ) < 1/(1-t) := (one_lt_div hs).mpr (by linarith)
  have he : (1/t).HolderConjugate (1/(1-t)) :=
    Real.holderConjugate_iff.mpr ⟨hp,by simp [one_div]⟩
  rw [Matrix.mul_assoc _ (exp _)]
  apply (trace_holder he _ _).trans
  apply (mul_le_mul (sn_mul_right hp _ _) (sn_mul_right hq _ _) (nonneg _ _)
    (mul_nonneg (nonneg _ _) (norm_nonneg _))).trans
  rw [exp_schatten hk h,exp_schatten hl hs]
  let v := max (weight K) (weight L)
  have hv : 0 < v := hm.trans_le (le_max_left _ _)
  calc
    _ ≤ (v^t * ‖D‖) * (v^(1-t) * 1) := by
      have h₁ : weight K ≤ v := le_max_left _ _
      have h₂ : weight L ≤ v := le_max_right _ _
      gcongr
    _ = _ := by rw [mul_one,mul_right_comm,← Real.rpow_add hv,show t+(1-t) = 1 by ring,
        Real.rpow_one]

def bridge (K L W : Op A) (t : ℝ) := exp (t • K) * W * exp ((1-t) • L)

theorem bridge_deriv (K L W : Op A) (t : ℝ) :
    HasDerivAt (bridge K L W) (bridge K L (K*W-W*L) t) t := by
  have hf := hasDerivAt_exp_smul_const K t
  have hg := (hasDerivAt_exp_smul_const' L (1-t)).scomp t
    ((hasDerivAt_id' t).const_sub (1:ℝ))
  convert! (hf.mul_const W).mul hg using 1
  simp only [bridge,Function.comp_apply,Matrix.mul_assoc,neg_smul,one_smul,
    Matrix.mul_neg,sub_eq_add_neg,Matrix.add_mul,Matrix.mul_add,Matrix.neg_mul]

theorem duhamel (hk : K.IsHermitian) (hl : L.IsHermitian) (W : Op A) :
    traceNorm (exp K * W - W * exp L) ≤ max (weight K) (weight L) * ‖K*W-W*L‖ := by
  obtain ⟨U,hu,he⟩ := (traceNorm_dual (exp K*W-W*exp L)).1
  let f (t : ℝ) := trace (bridge K L W t * U)
  let g (t : ℝ) := trace (bridge K L (K*W-W*L) t * U)
  have hd (t : ℝ) : HasDerivAt f (g t) t :=
    ((trCLM A).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t ((bridge_deriv K L W t).mul_const U)
  have ht := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t _ => (hd t).hasDerivWithinAt)
    (fun t h => exp_insert hk hl _ U hu (t := t) ⟨h.1,h.2.le⟩)
  rw [he,Matrix.sub_mul,trace_sub]
  apply (Complex.re_le_norm _).trans
  simpa [f,bridge,exp_zero] using ht

end Schatten
end Barrier

