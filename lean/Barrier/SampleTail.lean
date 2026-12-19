import Barrier.Typical

noncomputable section
open Matrix TwoD Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]

open Filter Topology SquareTrace
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

theorem rare_coefficients (p : I → ℝ) (w : I → A → ℝ)
    (hp : ∑ i, p i = 1) (hn : ∀ i, 0 ≤ p i) (hw : ∀ i, ∑ a, w i a = 1)
    (hnw : ∀ i a, 0 ≤ w i a) {E : ℝ}
    (he : E = ∑ i, p i * ∑ a, -(w i a * Real.log (w i a)))
    {δ u : ℝ} (hd : 0 < δ) (hu : 0 < u) :
    ∀ᶠ n : ℕ in atTop, (∑ x : Fin n → I, sampleWeight p x *
      (∑ y : Fin n → A, if Real.exp (n * (E+δ)) * (∏ k, w (x k) (y k)) < 1 then
        (∏ k, w (x k) (y k)) else 0)) ≤ u := by
  let b (z : I × A) := p z.1 * w z.1 z.2
  let f (z : I × A) := -Real.log (w z.1 z.2) - E
  have hb : ∑ z, b z = 1 := by
    simp only [b,Fintype.sum_prod_type,← Finset.mul_sum,hw,mul_one,hp]
  have hf : ∑ z, b z * f z = 0 := by
    unfold f
    simp_rw [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hb,one_mul]
    rw [sub_eq_zero,he,Fintype.sum_prod_type]
    simp only [b,mul_neg,mul_assoc,Finset.mul_sum]
  have hn' (z : I × A) : 0 ≤ b z := mul_nonneg (hn _) (hnw _ _)
  filter_upwards [rare_samples hb hn' hf hd hu] with n h
  let e : ((Fin n → I) × (Fin n → A)) ≃ (Fin n → I × A) :=
    ⟨fun z k => (z.1 k,z.2 k),fun z => (fun k => (z k).1,fun k => (z k).2),
      fun _ => rfl,fun _ => rfl⟩
  rw [← Equiv.sum_comp e,Fintype.sum_prod_type] at h
  apply le_trans _ h
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro y _
  have hM := Finset.prod_nonneg (s := Finset.univ) (fun k _ => hnw (x k) (y k))
  have hp' : 0 ≤ sampleWeight p x := Finset.prod_nonneg fun k _ => hn _
  have hW : sampleWeight b (e (x,y)) = sampleWeight p x * ∏ k, w (x k) (y k) := by
    simp only [sampleWeight,b,e,Equiv.coe_fn_mk,Finset.prod_mul_distrib]
  rw [hW]
  split
  next hlt =>
    by_cases hzero : ∏ k, w (x k) (y k) = 0
    · simp [hzero]
    have hpos := hM.lt_of_ne (Ne.symm hzero)
    have hg := Real.log_lt_log (mul_pos (Real.exp_pos _) hpos) hlt
    rw [Real.log_mul (Real.exp_pos _).ne' hzero,Real.log_exp,Real.log_one,Real.log_prod
      (Finset.prod_ne_zero_iff.mp hzero)] at hg
    have hs : (n:ℝ) * δ < sampleSum f (e (x,y)) := by
      simp only [sampleSum,f,e,Equiv.coe_fn_mk,Finset.sum_sub_distrib,Finset.sum_neg_distrib,
        Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      linarith
    rw [ite_eq_left hs]
  next =>
    rw [mul_zero]
    split
    · exact mul_nonneg hp' hM
    · exact le_rfl

end Barrier


