import Barrier.MeanCut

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

variable {R : Type} [Fintype R] [DecidableEq R] {ρ : Op (A × R × S × B)}

theorem live_average (h : State ρ) {K : ℝ}
    (hw : ∀ t, ∃ Q : POVM S, cmi (observe Q (ends (ends (dual ρ t)))) ≤
      K * recordSize A R S * (cmi (firstCut (dual ρ t)) ^ (1/9:ℝ) +
        cmi (amsu (dual ρ t)) ^ (1/8:ℝ))) :
    fOne (ends (ends ρ)) ≤ 4 * (K * recordSize A R S) *
      (∫ t, delta ρ t ^ (1/9:ℝ) + delta (joinLeft ρ) t ^ (1/8:ℝ) ∂edgeLaw) := by
  have hb (t) : fOne (ends (ends ρ)) ≤ 4 * (K * recordSize A R S) *
      (delta ρ t ^ (1/9:ℝ) + delta (joinLeft ρ) t ^ (1/8:ℝ)) := by
    obtain ⟨Q,hQ⟩ := hw t
    have he := fOne_observe_trim (dual_pure h t).1.outer.outer Q
    rw [live_identity h] at he
    rw [first_identity h,second_identity h] at hQ
    rw [mul_assoc]
    exact he.trans (mul_le_mul_of_nonneg_left hQ (by norm_num))
  have hc := (delta_cont h).rpow_const (fun _ => Or.inr (by norm_num : (0:ℝ) ≤ 1/9))
  have hd := (delta_cont h.joinLeft).rpow_const (fun _ => Or.inr (by norm_num : (0:ℝ) ≤ 1/8))
  have ht := integral_mono (integrable_const (fOne (ends (ends ρ))))
    ((edgeLaw_integrable (hc.add hd)).const_mul (4 * (K * recordSize A R S))) hb
  simp only [integral_const,probReal_univ,one_smul,Pi.add_apply,integral_const_mul] at ht
  exact ht

/-- The live separability estimate. The constant is independent of the
dimension of the exterior B. -/
theorem live_separable :
    ∃ C : ℝ, 0 < C ∧ ∀ (A R S B : Type) [Fintype A] [Fintype R] [Fintype S] [Fintype B]
      [DecidableEq A] [DecidableEq R] [DecidableEq S] [DecidableEq B]
      (ρ : Op (A × R × S × B)), State ρ →
      fOne (ends (ends ρ)) ≤ C * recordSize A R S ^ 2 *
        (cmi ρ ^ (1/32:ℝ) + cmi (joinLeft ρ) ^ (1/32:ℝ)) := by
  obtain ⟨K,hK,hq⟩ := two_cut_record
  have hp := factor_pos
  let C := max 1 (4*K*(1+factor))
  have hc : 1 ≤ C := le_max_left _ _
  refine ⟨C,by linarith,?_⟩
  intro A R S B _ _ _ _ _ _ _ _ ρ h
  have hn := (size_bounds h).1
  have ht : fOne (ends (ends ρ)) ≤ 1 := (fOne_bounds h.outer.outer).2
  have ha := h.cmi_nonneg
  have hb := h.joinLeft.cmi_nonneg
  have he : 1 ≤ C * recordSize A R S ^ 2 :=
    one_le_mul_of_one_le_of_one_le hc (one_le_pow₀ hn)
  rcases le_total (cmi ρ) 1 with h₁|h₁
  · rcases le_total (cmi (joinLeft ρ)) 1 with h₂|h₂
    · apply (live_average h (K := K) (fun t => hq _ _ _ _ _ _ (dual_pure h t))).trans
      apply (mul_le_mul_of_nonneg_left (two_moments h h₁ h₂)
        (by have : 0 < recordSize A R S := by linarith
            positivity : 0 ≤ 4*(K*recordSize A R S))).trans
      have hm : 4 * (K * recordSize A R S) * ((1+factor)*recordSize A R S) ≤
          C * recordSize A R S ^ 2 := by
        calc
          _ = 4*K*(1+factor) * recordSize A R S ^ 2 := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hm (by positivity)
    · exact ht.trans (one_le_mul_of_one_le_of_one_le he
        ((Real.one_le_rpow h₂ (by norm_num : (0:ℝ) ≤ 1/32)).trans
          (le_add_of_nonneg_left (by positivity))))
  · exact ht.trans (one_le_mul_of_one_le_of_one_le he
      ((Real.one_le_rpow h₁ (by norm_num : (0:ℝ) ≤ 1/32)).trans
        (le_add_of_nonneg_right (by positivity))))

end DoubleCut
end Barrier

