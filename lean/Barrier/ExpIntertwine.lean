import Barrier.Duhamel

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

theorem trace_triangle (X Y : Op A) :
    traceNorm (X+Y) ≤ traceNorm X + traceNorm Y := by
  simpa only [sn_one] using triangle (p := 1) le_rfl X Y

theorem trace_scale (X : Op A) {a : ℝ} (ha : 0 ≤ a) : traceNorm (a • X) = a * traceNorm X := by
  have he (U : Op A) : (trace ((a • X)*U)).re = a*(trace (X*U)).re := by
    rw [Matrix.smul_mul,trace_smul,Complex.real_smul,Complex.re_ofReal_mul]
  apply le_antisymm
  · obtain ⟨U,hu,ht⟩ := (traceNorm_dual (a • X)).1
    rw [ht,he]
    exact mul_le_mul_of_nonneg_left ((traceNorm_dual X).2 ⟨U,hu,rfl⟩) ha
  obtain ⟨U,hu,ht⟩ := (traceNorm_dual X).1
  rw [ht,← he]
  exact (traceNorm_dual _).2 ⟨U,hu,rfl⟩

theorem trace_reverse (X Y : Op A) : traceNorm (X-Y) = traceNorm (Y-X) := by
  rw [show X-Y = -(Y-X) by abel,show ∀ Z : Op A, traceNorm (-Z) = traceNorm Z by
    intro Z; simp [traceNorm]]

theorem exp_trace_right (hk : K.IsHermitian) (D : Op A) :
    traceNorm (exp K * D) ≤ weight K * ‖D‖ := by
  obtain ⟨U,hu,ht⟩ := (traceNorm_dual (exp K * D)).1
  rw [ht,Matrix.mul_assoc]
  exact (Complex.re_le_norm _).trans ((exp_trace_le hk _).trans
    (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) hu)) (weight_pos hk).le))

theorem exp_trace_left (hk : K.IsHermitian) (D : Op A) :
    traceNorm (D * exp K) ≤ weight K * ‖D‖ := by
  obtain ⟨U,hu,ht⟩ := (traceNorm_dual (D * exp K)).1
  rw [ht,Matrix.mul_assoc,trace_mul_comm D,Matrix.mul_assoc]
  exact (Complex.re_le_norm _).trans ((exp_trace_le hk _).trans
    (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) hu)) (weight_pos hk).le))

theorem intertwine (hk : K.IsHermitian) (hl : L.IsHermitian) (W : Op A) :
    traceNorm (exp K - exp L) ≤
      max (weight K) (weight L) * (‖K*W-W*L‖ + 2*‖W-1‖) := by
  have he : exp K - exp L =
      (exp K * W - W * exp L) + (exp K * (1-W) + (W-1) * exp L) := by
    rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,Matrix.one_mul]
    abel
  rw [he]
  apply (trace_triangle _ _).trans
  rw [mul_add]
  apply add_le_add (duhamel hk hl W)
  apply (trace_triangle _ _).trans
  apply (add_le_add (exp_trace_right hk _) (exp_trace_left hl _)).trans
  rw [norm_sub_rev (1 : Op A),two_mul,mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

def thermal (K : Op A) := (weight K)⁻¹ • exp K

theorem thermal_of_le (hk : K.IsHermitian) (hl : L.IsHermitian)
    (he : weight L ≤ weight K) :
    weight K * traceNorm (thermal K - thermal L) ≤ 2 * traceNorm (exp K - exp L) := by
  have hs : weight K • (thermal K-thermal L) =
      (exp K-exp L) + -((weight K-weight L) • thermal L) := by
    have hu (Z : Op A) (h : Z.IsHermitian) : weight Z • thermal Z = exp Z :=
      smul_inv_smul₀ (weight_pos h).ne' _
    rw [smul_sub,hu K hk,sub_smul,hu L hl]
    abel
  have hb : weight K-weight L ≤ traceNorm (exp K-exp L) := by
    refine (traceNorm_dual _).2 ⟨1,norm_one.le,?_⟩
    rw [Matrix.mul_one,trace_sub,Complex.sub_re]
    rfl
  rw [← trace_scale _ (weight_pos hk).le,hs,two_mul]
  apply (trace_triangle _ _).trans
  apply add_le_add le_rfl
  have ha : traceNorm (thermal L) = 1 := by
    rw [thermal,traceNorm_psd (exp_state hl).1,(exp_state hl).2,Complex.one_re]
  rw [show ∀ Z : Op A, traceNorm (-Z) = traceNorm Z by intro Z; simp [traceNorm],
    trace_scale _ (sub_nonneg.mpr he),ha,mul_one]
  exact hb

theorem thermal_compare (hk : K.IsHermitian) (hl : L.IsHermitian) (W : Op A) :
    traceNorm (thermal K-thermal L) ≤ 2*(‖K*W-W*L‖ + 2*‖W-1‖) := by
  have hh : max (weight K) (weight L) * traceNorm (thermal K-thermal L) ≤
      2 * traceNorm (exp K-exp L) := by
    rcases le_total (weight L) (weight K) with h|h
    · rw [max_eq_left h]; exact thermal_of_le hk hl h
    rw [max_eq_right h,trace_reverse,trace_reverse (exp K)]
    exact thermal_of_le hl hk h
  apply le_of_mul_le_mul_left _ ((weight_pos hk).trans_le (le_max_left _ (weight L)))
  rw [mul_left_comm]
  exact hh.trans (mul_le_mul_of_nonneg_left (intertwine hk hl W) (by norm_num))

end Schatten
end Barrier

