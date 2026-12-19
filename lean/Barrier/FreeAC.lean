import Barrier.FreeSlope
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder ComplexConjugate
open TwoD TwoD.B
namespace Barrier.Production
open Schatten
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]
  {K H U : Op S} {β t u v T : ℝ} {P : Propagator S} {L : ℝ → SuperC S}

variable {f : ℝ → Op A} {D : Op A}

theorem payment_le (K D ρ : Op A) :
    payment K D ρ ≤ ‖trCLM A‖ * ‖QIT.mlog ρ + K‖ * ‖D‖ := by
  refine (Complex.re_le_norm _).trans ?_
  apply ((trCLM A).le_opNorm (D * (QIT.mlog ρ + K))).trans
  rw [mul_assoc,mul_comm ‖QIT.mlog ρ + K‖]
  exact mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _)

theorem free_ac (K : Op A) (h : ∀ t ∈ uIcc u v, State (f t))
    (hp : ∀ t ∈ uIcc u v, (f t).PosDef)
    (ha : AbsolutelyContinuousOnInterval f u v) :
    AbsolutelyContinuousOnInterval (free K ∘ f) u v := by
  have hc : ContinuousOn (fun t => QIT.mlog (f t) + K) (uIcc u v) :=
    (log_curve ha.continuousOn hp).add continuousOn_const
  obtain ⟨C,hC⟩ := isCompact_uIcc.exists_bound_of_continuousOn hc
  let b := (‖trCLM A‖ * C).toNNReal
  have he (s) (hs : s ∈ uIcc u v) (t) (ht : t ∈ uIcc u v) :
      free K (f s) - free K (f t) ≤ (b : ℝ) * dist (f s) (f t) := by
    rw [dist_eq_norm]
    refine (supporting' K (h s hs) (hp s hs) (h t ht) (hp t ht)).trans
      ((payment_le K _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)))
    exact (mul_le_mul_of_nonneg_left (hC s hs) (norm_nonneg _)).trans (Real.le_coe_toNNReal _)
  have hl : LipschitzOnWith b (free K) (f '' uIcc u v) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨s,hs,rfl⟩ _ ⟨t,ht,rfl⟩
    rw [Real.dist_eq,abs_sub_le_iff]
    exact ⟨he s hs t ht,by rw [dist_comm]; exact he t ht s hs⟩
  exact hl.comp_absolutelyContinuousOnInterval (Set.mapsTo_image _ _) ha

end Barrier.Production

