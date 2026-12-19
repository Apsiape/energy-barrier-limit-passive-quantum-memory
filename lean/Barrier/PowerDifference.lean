import Barrier.HolderProduct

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


theorem power_difference {m : ℕ} (hm : 0 < m) (hp : (m : ℝ) ≤ p)
    (hx : sn p X ≤ 1) (hy : sn p Y ≤ 1) :
    sn (p/m) (X^m) ≤ 1 ∧
      sn (p/m) (X^m - Y^m) ≤ m * sn p (X-Y) := by
  induction m with
  | zero => omega
  | succ n ih =>
    by_cases hn : n = 0
    · simpa [hn] using And.intro hx (le_refl (sn p (X-Y)))
    have hn' : 0 < (n : ℝ) := by positivity
    have hp' : 0 < p := lt_of_lt_of_le (by positivity) hp
    have hr : 1 ≤ p/↑(n+1) := (one_le_div (by positivity)).mpr hp
    have he : (p/↑(n+1))/(p/n) + (p/↑(n+1))/p = 1 := by
      push_cast
      field_simp
    have hh := sn_product hr (div_pos hp' hn') hp' he (A := A)
    obtain ⟨ha,hb⟩ := ih (Nat.pos_of_ne_zero hn) (le_trans (by exact_mod_cast n.le_succ) hp)
    constructor
    · rw [pow_succ]
      exact (hh _ _).trans ((mul_le_of_le_one_right (nonneg _ _) hx).trans ha)
    have hd : X^(n+1)-Y^(n+1) = X^n * (X-Y) + (X^n-Y^n)*Y := by
      rw [pow_succ,pow_succ,Matrix.mul_sub,Matrix.sub_mul]
      abel
    rw [hd]
    apply (triangle hr _ _).trans
    apply (add_le_add ((hh _ _).trans (mul_le_of_le_one_left (nonneg _ _) ha))
      ((hh _ _).trans ((mul_le_of_le_one_right (nonneg _ _) hy).trans hb))).trans_eq
    push_cast
    ring

theorem power_trace_distance {m : ℕ} (hm : 0 < m)
    (hx : sn m X ≤ 1) (hy : sn m Y ≤ 1) :
    traceNorm (X^m - Y^m) ≤ m * sn m (X-Y) := by
  have h := (power_difference hm le_rfl hx hy).2
  rwa [div_self (by positivity : (m : ℝ) ≠ 0),sn_one] at h

theorem gram_trace_distance {m : ℕ} (hm : 0 < m)
    (hx : sn (2*m) X ≤ 1) (hy : sn (2*m) Y ≤ 1) :
    traceNorm ((Xᴴ*X)^m - (Yᴴ*Y)^m) ≤ 2*m * sn (2*m) (X-Y) := by
  have hu : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have hp : 1 < 2*(m : ℝ) := by linarith
  have ht : 0 < 2*(m : ℝ) := zero_lt_one.trans hp
  have hh := sn_product hu ht ht (by field_simp; ring) (A := A)
  have he (T : Op A) (h : sn (2*m) T ≤ 1) : sn m (Tᴴ*T) ≤ 1 := by
    apply (hh _ _).trans
    rw [sn_adj hp]
    exact (mul_le_of_le_one_left (nonneg _ _) h).trans h
  apply (power_trace_distance hm (he X hx) (he Y hy)).trans
  rw [show (2:ℝ)*m*sn (2*m) (X-Y) = m*(2*sn (2*m) (X-Y)) by ring]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [show Xᴴ*X-Yᴴ*Y = Xᴴ*(X-Y)+(X-Y)ᴴ*Y by
    rw [conjTranspose_sub,Matrix.mul_sub,Matrix.sub_mul]; abel,two_mul]
  apply (triangle hu _ _).trans
  apply add_le_add
  · apply (hh _ _).trans
    rw [sn_adj hp]
    exact mul_le_of_le_one_left (nonneg _ _) hx
  · apply (hh _ _).trans
    rw [sn_adj hp]
    exact mul_le_of_le_one_right (nonneg _ _) hy

end Schatten
end Barrier

