import Barrier.Lists

noncomputable section
open Matrix TwoD Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]

open SquareTrace

/-- A one-sided entropy estimate. The additive constant disappears after
normalization by the number of pairs. This also works for fractional weights. -/
theorem scalar_cut (p r : ℝ) (hp : 0 ≤ p) (hr : 0 < r) :
    -(p * Real.log p) ≤ p * Real.log r + 1/r := by
  rcases hp.eq_or_lt with he|hp
  · rw [← he]
    simp [hr.le]
  have h := Real.log_le_sub_one_of_pos (show 0 < (p*r)⁻¹ by positivity)
  rw [Real.log_inv,Real.log_mul hp.ne' hr.ne',mul_inv] at h
  have h' := mul_le_mul_of_nonneg_left h hp.le
  rw [mul_sub,← mul_assoc,mul_inv_cancel₀ hp.ne',one_mul] at h'
  rw [one_div]
  linarith

theorem weighted_cut (p f : A → ℝ) (hp : ∀ i, 0 ≤ p i) (hf : ∀ i, 0 ≤ f i)
    {r : ℝ} (hr : 0 < r) (hm : ∑ i, f i ≤ r) :
    ∑ i, (-(p i * Real.log (p i))) * f i ≤ (∑ i, p i * f i) * Real.log r + 1 := by
  calc
    _ ≤ ∑ i, (p i * f i * Real.log r + f i / r) := by
      apply Finset.sum_le_sum
      intro i _
      apply (mul_le_mul_of_nonneg_right (scalar_cut (p i) r (hp i) hr) (hf i)).trans_eq
      ring
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.sum_div]
      exact add_le_add_right ((div_le_one hr).mpr hm) _

theorem entropy_cut (p f : A → ℝ) (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1)
    (hf : ∀ i, f i ∈ Icc (0:ℝ) 1) {r : ℝ} (hr : 1 ≤ r) (hm : ∑ i, f i ≤ r) :
    ∑ i, -(p i * Real.log (p i)) ≤ Real.log r + 2 +
      (1 - ∑ i, p i * f i) * Real.log (Fintype.card A) := by
  have hn : (0:ℝ) < Fintype.card A := by
    by_contra! hu
    have he : Fintype.card A = 0 := by exact_mod_cast le_antisymm hu (by positivity)
    have := Fintype.card_eq_zero_iff.mp he
    simp at ht
  have h₁ := weighted_cut p f hp (fun i => (hf i).1) (by linarith : 0 < r) hm
  have h₂ := weighted_cut p (fun i => 1 - f i) hp (fun i => sub_nonneg.mpr (hf i).2) hn
    (by simp [Finset.sum_sub_distrib,Finset.sum_nonneg (s := Finset.univ) (fun i _ => (hf i).1)])
  have h₃ : ∑ i, p i * f i ≤ 1 :=
    (Finset.sum_le_sum fun i _ => mul_le_of_le_one_right (hp i) (hf i).2).trans_eq ht
  simp only [mul_sub,mul_one,Finset.sum_sub_distrib,ht] at h₂
  linarith [mul_le_of_le_one_left (Real.log_nonneg hr) h₃]

/-- A rank-budget effect on the left register gives the needed entropy
upper bound directly, even if it does not commute with the marginal. -/
theorem entropy_effect {ρ T : Op A} (h : State ρ) (ht : 0 ≤ T) (hu : T ≤ 1)
    {r : ℝ} (hr : 1 ≤ r) (hm : mass T ≤ r) :
    H ρ ≤ Real.log r + 2 + (1 - mass (ρ * T)) * Real.log (Fintype.card A) := by
  let U := h.1.isHermitian.eigenvectorUnitary
  let f := fun i => (rotate U T i i).re
  have h₁ : 0 ≤ rotate U T := by
    rw [rotate,Unitary.conjStarAlgAut_star_apply]
    exact (ht.posSemidef.conjTranspose_mul_mul_same _).nonneg
  have h₂ : rotate U T ≤ 1 := by
    rw [rotate,Unitary.conjStarAlgAut_star_apply]
    have he := amp_mono (U : Op A)ᴴ hu
    rw [conjTranspose_conjTranspose,Matrix.mul_one,show (U : Op A)ᴴ * (U : Op A) = 1 from U.property.1] at he
    exact he
  have hf (i : A) : f i ∈ Icc (0:ℝ) 1 := by
    refine ⟨(Complex.nonneg_iff.mp h₁.posSemidef.diag_nonneg).1,?_⟩
    have he := (Complex.nonneg_iff.mp ((sub_nonneg.mpr h₂).posSemidef.diag_nonneg
      (i := i))).1
    simp only [Matrix.sub_apply,Matrix.one_apply_eq,Complex.sub_re,Complex.one_re] at he
    exact sub_nonneg.mp he
  have hb : ∑ i, f i ≤ r := by
    rw [← rotate_mass U] at hm
    simpa only [mass,trace,Complex.re_sum,diag_apply] using hm
  have he : mass (ρ*T) = ∑ i, h.1.isHermitian.eigenvalues i * f i := by
    rw [← rotate_mass U,map_mul,rotate_diag h.1.isHermitian]
    simp only [mass,trace,diag_apply,Complex.re_sum,realDiag,diagonal_mul,Complex.re_ofReal_mul]
    rfl
  rw [he,H,dite_eq_left h.1.isHermitian]
  exact entropy_cut _ f h.1.eigenvalues_nonneg
    (Houghton.sum_eig_of_trace h.1.isHermitian h.2) hf hr hb

end Barrier


