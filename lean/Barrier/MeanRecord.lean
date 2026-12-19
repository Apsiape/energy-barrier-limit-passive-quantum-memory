import Barrier.RingMean

noncomputable section
open Matrix TwoD Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]

open Filter Topology SquareTrace
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

variable {C D E F : Type} [Fintype C] [Fintype D] [Fintype E] [Fintype F]
  [DecidableEq C] [DecidableEq D] [DecidableEq E] [DecidableEq F]


namespace RingRecord

variable {X P R W T Z : Type} [Fintype X] [Fintype P] [Fintype R] [Fintype W] [Fintype T]
  [Fintype Z] [DecidableEq X] [DecidableEq P] [DecidableEq R] [DecidableEq W]
  [DecidableEq T] [DecidableEq Z]


open DoubleCut MeasureTheory


theorem record_large {ρ : Op (Live (X × P) R S W T F)} (h : State ρ) (hu : 1 ≤ bar ρ) :
    (∫ t, best ρ t ∂edgeLaw) ≤ 4 * recordSize (X × P) R S * bar ρ ^ (1/9:ℝ) := by
  have := h.left.left.inhabited
  have := h.left.right.inhabited
  have hn := (size_bounds h).1
  have hp := (size_bounds h).2.1
  rw [logDim_prod] at hp
  have he := integral_mono (best_integrable h) (integrable_const _) (best_trivial h)
  rw [integral_const,probReal_univ,one_smul] at he
  exact (he.trans (by linarith [logDim_nonneg P] :
    4 * Real.log (Fintype.card X) ≤ 4 * recordSize (X × P) R S)).trans
      (le_mul_of_one_le_right (by linarith) (Real.one_le_rpow hu (by norm_num)))

/-- Universal local mean bound used in both dimension regimes. -/
theorem mean_record :
    ∃ K : ℝ, 0 < K ∧ ∀ (X P R S W T F : Type)
      [Fintype X] [Fintype P] [Fintype R] [Fintype S] [Fintype W] [Fintype T] [Fintype F]
      [DecidableEq X] [DecidableEq P] [DecidableEq R] [DecidableEq S]
      [DecidableEq W] [DecidableEq T] [DecidableEq F]
      (ρ : Op (Live (X × P) R S W T F)), State ρ →
      (∫ t, best ρ t ∂edgeLaw) ≤ K * recordSize (X × P) R S * bar ρ ^ (1/9:ℝ) := by
  obtain ⟨K,hk,hd⟩ := best_direct
  refine ⟨max (1+2*K) 4,by positivity,?_⟩
  intro X P R S W T F _ _ _ _ _ _ _ _ _ _ _ _ _ _ ρ h
  have hn : 0 ≤ recordSize (X × P) R S := zero_le_one.trans (size_bounds h).1
  have hz := bar_nonneg h
  rcases le_total (bar ρ) 1 with hu|hu
  · exact (small_bar h hu hk (hd _ _ _ _ _ _ _ _ h)).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hn) (by positivity))
  · exact (record_large h hu).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hn) (by positivity))

theorem bar_eq {ρ : Op (Live A R S W T F)} (h : State ρ) :
    bar ρ = (∫ t, delta ρ t ∂edgeLaw) + ((∫ t, delta (joinLeft ρ) t ∂edgeLaw) +
      (∫ t, delta (joinLeft (joinLeft ρ)) t ∂edgeLaw)) := by
  have ha := edgeLaw_integrable (delta_cont h)
  have hb := edgeLaw_integrable (delta_cont h.joinLeft)
  have hc := edgeLaw_integrable (delta_cont h.joinLeft.joinLeft)
  unfold bar total
  rw [← integral_add hb hc]
  exact integral_add ha (hb.add hc)

theorem bar_bound {ρ : Op (Live A R S W T F)} (h : State ρ) :
    bar ρ ≤ factor * recordSize A R S * (cmi ρ ^ (3/8:ℝ) +
      cmi (joinLeft ρ) ^ (3/8:ℝ) + cmi (joinLeft (joinLeft ρ)) ^ (3/8:ℝ)) := by
  have := h.left.inhabited
  have := h.right.left.inhabited
  have := h.right.right.left.inhabited
  have hn : 1 + Real.log (Fintype.card ((A × R) × S)) = recordSize A R S := by
    simp only [recordSize,logDim_prod,add_assoc]
  have hp := factor_pos.le
  obtain ⟨_,ha,hb⟩ := size_bounds h
  rw [bar_eq h,add_assoc (cmi ρ ^ (3/8:ℝ)),mul_add,mul_add]
  exact add_le_add ((doubling h).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ha hp) (Real.rpow_nonneg h.cmi_nonneg _)))
    (add_le_add ((doubling h.joinLeft).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hb hp) (Real.rpow_nonneg h.joinLeft.cmi_nonneg _)))
      (by rw [← hn]; exact doubling h.joinLeft.joinLeft))

end RingRecord
end Barrier

