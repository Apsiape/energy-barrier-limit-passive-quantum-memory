import Barrier.PlanarPeriod

noncomputable section
open Matrix TwoD TwoD.B
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier.Planar
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
set_option linter.unusedSectionVars false

variable {μ : Micro} {L : ℕ} {periodic : Bool} {loc : S → Point μ L}


theorem span_axis (periodic : Bool) (x y : Fin L) :
    spanLen periodic L ((x.val:ℤ)-y.val) = distAxis periodic x y := by
  have hu := span_abs periodic L ((x.val:ℤ)-y.val)
  obtain ⟨k,hk,he⟩ := span_attain periodic L ((x.val:ℤ)-y.val)
  cases periodic with
  | false =>
    have hz : k = 0 := hk.resolve_left (by decide)
    rw [hz,zero_mul,add_zero] at he
    simp only [distAxis,Bool.false_eq_true,ite_false]
    omega
  | true =>
    have h₁ := span_le (periodic := true) L ((x.val:ℤ)-y.val) (k := 1) (Or.inl rfl)
    have h₂ := span_le (periodic := true) L ((x.val:ℤ)-y.val) (k := -1) (Or.inl rfl)
    rw [one_mul] at h₁
    rw [neg_one_mul] at h₂
    simp only [distAxis,ite_true,cycleDist]
    rcases lt_trichotomy k 0 with h|h|h
    · have ht := mul_le_mul_of_nonneg_right (show k ≤ -1 by omega) (Int.natCast_nonneg L)
      rw [neg_one_mul] at ht
      omega
    · rw [h,zero_mul,add_zero] at he
      omega
    · have ht := mul_le_mul_of_nonneg_right (show 1 ≤ k by omega) (Int.natCast_nonneg L)
      rw [one_mul] at ht
      omega

theorem span_window {x y : ℤ} {r : ℕ} (hd : spanLen periodic L (x-y) ≤ r) :
    spanLen periodic L y ≤ spanLen periodic L x + r ∧
      spanLen periodic L x ≤ spanLen periodic L y + r := by
  have he := span_shift periodic L y x
  rw [← neg_sub x y,span_neg] at he
  exact ⟨he.trans (Nat.add_le_add_left hd _),
    (span_shift periodic L x y).trans (Nat.add_le_add_left hd _)⟩

/-- A pair of determinant-one diagonal projections. Its inverse is
integral, so it also separates sites modulo an even side length. -/
def diagonalStep (steep : Bool) (x y : ℤ) := if steep then x+y+y else x+y

theorem diagonal_window (steep periodic : Bool) (L : ℕ) {x y : ℤ} {r : ℕ}
    (hx : spanLen periodic L x ≤ r) (hy : spanLen periodic L y ≤ r) :
    spanLen periodic L (diagonalStep steep x y) ≤ 3*r := by
  have h := span_add periodic L x y
  have h' := span_add periodic L (x+y) y
  cases steep <;> simp only [diagonalStep,Bool.false_eq_true,ite_false,ite_true] <;> omega

theorem diagonal_inverse (periodic : Bool) (L : ℕ) (x y : ℤ) {r : ℕ}
    (ha : spanLen periodic L (diagonalStep false x y) ≤ r)
    (hb : spanLen periodic L (diagonalStep true x y) ≤ r) :
    spanLen periodic L x ≤ 3*r ∧ spanLen periodic L y ≤ 3*r := by
  have h₁ := span_sub periodic L (x+y+y) (x+y)
  rw [add_sub_cancel_left] at h₁
  have h₂ := span_sub periodic L (x+y) y
  rw [add_sub_cancel_right] at h₂
  simp only [diagonalStep,Bool.false_eq_true,ite_false,ite_true] at ha hb
  omega

end Barrier.Planar

