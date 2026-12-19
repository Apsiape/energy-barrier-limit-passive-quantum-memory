import Barrier.Singular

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


theorem col_sq (hx : ‖X‖ ≤ 1) (j : A) : ∑ i, ‖X i j‖^2 ≤ 1 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) ((col_le X j).trans hx) 2
  rw [EuclideanSpace.norm_sq_eq,one_pow] at h
  exact h

theorem row_sq (hx : ‖X‖ ≤ 1) (i : A) : ∑ j, ‖X i j‖^2 ≤ 1 := by
  have hh : ‖Xᴴ‖ ≤ 1 := by rwa [Matrix.l2_opNorm_conjTranspose]
  simpa using col_sq hh i

theorem row_weight (hx : ‖X‖ ≤ 1) (hy : ‖Y‖ ≤ 1) (i : A) :
    ∑ j, ‖X i j‖ * ‖Y j i‖ ≤ 1 := by
  calc
    _ ≤ ∑ j, (‖X i j‖^2 + ‖Y j i‖^2) / 2 :=
      Finset.sum_le_sum fun j _ => by nlinarith [sq_nonneg (‖X i j‖ - ‖Y j i‖)]
    _ ≤ 1 := by rw [← Finset.sum_div,Finset.sum_add_distrib]; linarith [row_sq hx i,col_sq hy i]

theorem price_sum (hx : ‖X‖ ≤ 1) (hy : ‖Y‖ ≤ 1) {d : A → ℝ} (hd : ∀ i, 0 ≤ d i) :
    ∑ i, ∑ j, d i * (‖X i j‖ * ‖Y j i‖) ≤ ∑ i, d i := by
  apply Finset.sum_le_sum
  intro i _
  rw [← Finset.mul_sum]
  exact mul_le_of_le_one_right (hd i) (row_weight hx hy i)

/-- Trace Hölder for two diagonal spectra and two intervening contractions. -/
theorem sandwich_unit (hpq : p.HolderConjugate q) (hx : ‖X‖ ≤ 1) (hy : ‖Y‖ ≤ 1)
    {a b : A → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hs : ∑ i, a i ^ p ≤ 1) (ht : ∑ i, b i ^ q ≤ 1) :
    ‖trace (realDiag a * X * realDiag b * Y)‖ ≤ 1 := by
  have hp := hpq.pos
  have hq := hpq.symm.pos
  have he : trace (realDiag a * X * realDiag b * Y) =
      ∑ i, ∑ j, ((a i : ℂ) * X i j * (b j : ℂ)) * Y j i := by
    apply Finset.sum_congr rfl
    intro i _
    rw [diag_apply,Matrix.mul_apply]
    simp only [realDiag,mul_diagonal,diagonal_mul]
  rw [he]
  calc
    _ ≤ ∑ i, ∑ j, (a i ^ p / p + b j ^ q / q) * (‖X i j‖ * ‖Y j i‖) := by
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro i _
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
        Real.norm_eq_abs,abs_of_nonneg (ha i),abs_of_nonneg (hb j),
        mul_right_comm (a i),mul_assoc]
      exact mul_le_mul_of_nonneg_right (Real.young_inequality_of_nonneg (ha i) (hb j) hpq)
        (by positivity)
    _ ≤ (∑ i, a i^p / p) + ∑ j, b j^q / q := by
      simp only [add_mul,Finset.sum_add_distrib]
      apply add_le_add (price_sum hx hy (fun i => div_nonneg (Real.rpow_nonneg (ha i) _) hp.le))
      rw [Finset.sum_comm]
      simp_rw [mul_comm ‖X _ _‖ ‖Y _ _‖]
      exact price_sum hy hx fun j => div_nonneg (Real.rpow_nonneg (hb j) _) hq.le
    _ ≤ 1 := by
      rw [← Finset.sum_div,← Finset.sum_div]
      apply (add_le_add (div_le_div_of_nonneg_right hs hp.le)
        (div_le_div_of_nonneg_right ht hq.le)).trans_eq
      simpa only [one_div] using hpq.inv_add_inv_eq_one

end Schatten
end Barrier

