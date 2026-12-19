import Barrier.ExpIntertwine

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

theorem thermal_log {B : Op A} (hb : IsStrictlyPositive B) {m : ℕ}
    (hs : State (B^m)) :
    thermal ((m:ℝ) • CFC.log B) = B^m := by
  have he : exp ((m:ℝ) • CFC.log B) = B^m := by
    rw [Nat.cast_smul_eq_nsmul,Matrix.exp_nsmul,CFC.exp_log _ hb]
  rw [thermal,weight,he,hs.2,Complex.one_re,inv_one,one_smul]

theorem thermal_gibbs (K : Op A) : thermal (-K) = gibbs 1 K := by
  simp [thermal,weight,gibbs,partition,boltz]

theorem gibbs_stability (hk : K.IsHermitian) (hl : L.IsHermitian) :
    traceNorm (gibbs 1 K - gibbs 1 L) ≤ 2*‖K-L‖ := by
  have ht := thermal_compare hk.neg hl.neg 1
  rwa [thermal_gibbs,thermal_gibbs,Matrix.mul_one,Matrix.one_mul,
    neg_sub_neg,norm_sub_rev,sub_self,norm_zero,mul_zero,add_zero] at ht

/-- A near-identity approximate intertwiner is enough. No lower spectral bound on B
enters the result. -/
theorem thermal_patch {B : Op A} (hb : IsStrictlyPositive B) {m : ℕ} (hs : State (B^m))
    (hl : L.IsHermitian) (W : Op A) :
    traceNorm (B^m - gibbs 1 ((m:ℝ) • L)) ≤
      2 * ((m:ℝ) * ‖(-CFC.log B)*W - W*L‖ + 2*‖W-1‖) := by
  have hk : ((m:ℝ) • CFC.log B).IsHermitian :=
    (log_herm B).smul (by simp [IsSelfAdjoint])
  have hl' : ((m:ℝ) • L).IsHermitian := hl.smul (by simp [IsSelfAdjoint])
  have he := thermal_compare hk hl'.neg W
  rw [thermal_log hb hs,thermal_gibbs] at he
  apply he.trans_eq
  have hr : (m:ℝ) • CFC.log B * W - W * -((m:ℝ) • L) =
      -((m:ℝ) • ((-CFC.log B)*W - W*L)) := by
    rw [Matrix.smul_mul,Matrix.mul_neg,Matrix.mul_smul,Matrix.neg_mul,
      smul_sub,smul_neg]; abel
  rw [hr,norm_neg,norm_smul,Real.norm_of_nonneg (Nat.cast_nonneg _)]

end Schatten
end Barrier

