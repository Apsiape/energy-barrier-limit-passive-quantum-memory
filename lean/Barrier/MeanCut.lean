import Barrier.PairedCuts

noncomputable section
open Matrix TwoD Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]


namespace DoubleCut
variable {C D : Type} [Fintype C] [Fintype D] [DecidableEq C] [DecidableEq D]

open MeasureTheory

theorem moment {ρ : Op (A × S × B)} (h : State ρ) (hx : cmi ρ ≤ 1)
    {n : ℝ} (hn : 1 + Real.log (Fintype.card A) ≤ n)
    {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) (hl : 1/32 ≤ 3/8*p) :
    (∫ t, delta ρ t ^ p ∂edgeLaw) ≤
      ((1+factor) * n) * cmi ρ ^ (1/32 : ℝ) := by
  have := h.left.inhabited
  have ha := logDim_nonneg A
  have hb := factor_pos
  have hn' : 1 ≤ n := by linarith
  have h₁ : 1 ≤ (1+factor)*n := one_le_mul_of_one_le_of_one_le (by linarith) hn'
  have h₂ := h.cmi_nonneg
  have hd (t) : 0 ≤ delta ρ t := (delta_state h t).cmi_nonneg
  apply (edge_rpow (delta_cont h) hd hp hu).trans
  have he : (∫ t, delta ρ t ∂edgeLaw) ≤ ((1+factor)*n) * cmi ρ ^ (3/8:ℝ) :=
    (doubling h).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (by linarith) hn (by linarith) (by linarith)) (by positivity))
  apply (Real.rpow_le_rpow (integral_nonneg hd) he hp).trans
  rw [Real.mul_rpow (by linarith : 0 ≤ (1+factor)*n) (by positivity),← Real.rpow_mul h₂]
  apply mul_le_mul (Real.rpow_le_self_of_one_le h₁ hu) _
    (Real.rpow_nonneg h₂ _) (by linarith)
  rcases h₂.eq_or_lt with h₀|h₀
  · rw [← h₀,Real.zero_rpow (by linarith : 3/8*p ≠ 0), Real.zero_rpow (by norm_num : (1/32:ℝ) ≠ 0)]
  · exact Real.rpow_le_rpow_of_exponent_ge h₀ hx hl

variable {R : Type} [Fintype R] [DecidableEq R] {ρ : Op (A × R × S × B)}

theorem size_bounds (h : State ρ) :
    1 ≤ recordSize A R S ∧ 1 + Real.log (Fintype.card A) ≤ recordSize A R S ∧
      1 + Real.log (Fintype.card (A × R)) ≤ recordSize A R S := by
  have := h.left.inhabited
  have := h.right.left.inhabited
  have := h.right.right.left.inhabited
  simp only [recordSize,logDim_prod]
  exact ⟨by linarith [logDim_nonneg A,logDim_nonneg R,logDim_nonneg S],
    by linarith [logDim_nonneg R,logDim_nonneg S],by linarith [logDim_nonneg S]⟩

theorem two_moments (h : State ρ) (h₁ : cmi ρ ≤ 1) (h₂ : cmi (joinLeft ρ) ≤ 1) :
    (∫ t, delta ρ t ^ (1/9:ℝ) + delta (joinLeft ρ) t ^ (1/8:ℝ) ∂edgeLaw) ≤
      ((1+factor) * recordSize A R S) *
        (cmi ρ ^ (1/32:ℝ) + cmi (joinLeft ρ) ^ (1/32:ℝ)) := by
  obtain ⟨_,ha,hb⟩ := size_bounds h
  rw [integral_add (edgeLaw_integrable ((delta_cont h).rpow_const
    (fun _ => Or.inr (by norm_num : (0:ℝ) ≤ 1/9))))
    (edgeLaw_integrable ((delta_cont h.joinLeft).rpow_const
      (fun _ => Or.inr (by norm_num : (0:ℝ) ≤ 1/8)))),mul_add]
  exact add_le_add (moment h h₁ ha (by norm_num) (by norm_num) (by norm_num))
    (moment h.joinLeft h₂ hb (by norm_num) (by norm_num) (by norm_num))

end DoubleCut
end Barrier

