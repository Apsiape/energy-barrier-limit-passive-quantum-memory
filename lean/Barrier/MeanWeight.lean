import Barrier.Count

noncomputable section
open Matrix TwoD Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]

open Filter Topology SquareTrace
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

variable {m n : ℕ} {τ : Op (Registers A B m)} {η : Op (A × B)}

theorem trace_weight_le {W : Op A} (h : State W) (X Y : Op A)
    (he : weightSq W X = weightSq W Y) :
    (trace (X * W * Yᴴ)).re ≤ weightSq W X := by
  have hg := weightSq_nonneg h (X-Y)
  have hs : (trace (Y * W * Xᴴ)).re = (trace (X * W * Yᴴ)).re := by
    have he' := trace_conjTranspose (Y * W * Xᴴ)
    rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
      h.1.isHermitian.eq,← Matrix.mul_assoc] at he'
    rw [he',Complex.star_def,Complex.conj_re]
  unfold weightSq at *
  rw [conjTranspose_sub,Matrix.sub_mul,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,
    trace_sub,trace_sub,trace_sub,Complex.sub_re,Complex.sub_re,Complex.sub_re] at hg
  linarith

theorem average_weight (W : Op A) (X : I → Op A) (p : ℝ) :
    weightSq W (∑ i, p • X i) =
      p * (p * ∑ i, ∑ j, (trace (X i * W * (X j)ᴴ)).re) := by
  rw [← Finset.smul_sum,weightSq,conjTranspose_smul,star_trivial,
    Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,trace_smul,trace_smul,
    Complex.real_smul,Complex.re_ofReal_mul,Complex.real_smul,Complex.re_ofReal_mul]
  simp only [Finset.sum_mul,Finset.mul_sum,Matrix.conjTranspose_sum,trace_sum,Complex.re_sum]
  rw [Finset.sum_comm]

theorem average_difference {W : Op A} {X Y : I → Op A} {p : ℝ}
    (hs : ∑ _i : I, p = 1) (he : ∀ i, X i * W = Y i - W) :
    (∑ i, p • X i) * W = (∑ i, p • Y i) - W := by
  simp only [Finset.sum_mul,Matrix.smul_mul,he,smul_sub,Finset.sum_sub_distrib,
    ← Finset.sum_smul,hs,one_smul]

theorem clash_bound {r : ℕ} (hr : 0 < r) (W : Op A) (X : (Fin m → Fin r) → Op A)
    {c : ℝ} (hc : 0 ≤ c) (hx : ∀ u v, (trace (X u * W * (X v)ᴴ)).re ≤ clashes u v * c) :
    weightSq W (∑ u, (Fintype.card (Fin m → Fin r) : ℝ)⁻¹ • X u) ≤
      (m:ℝ)^2 * c / r^2 := by
  let k : ℝ := Fintype.card (Fin m → Fin r)
  let _ : NeZero r := ⟨hr.ne'⟩
  have hk : 0 < k := by unfold k; positivity
  have hu (u : Fin m → Fin r) : (∑ v, (trace (X u * W * (X v)ᴴ)).re) ≤
      ((m:ℝ)^2 * k / r^2) * c := by
    apply (Finset.sum_le_sum fun v _ => hx u v).trans
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (clashes_sum hr u) hc
  rw [average_weight]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun u _ => hu u) (inv_nonneg.mpr hk.le)) (inv_nonneg.mpr hk.le)).trans
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  change k⁻¹ * (k⁻¹ * (k * _)) ≤ _
  apply le_of_eq
  field_simp

end Barrier


