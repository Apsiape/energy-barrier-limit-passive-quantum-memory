import Barrier.PowerLimit

noncomputable section
open Matrix TwoD Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]


namespace DoubleCut
variable {C D : Type} [Fintype C] [Fintype D] [DecidableEq C] [DecidableEq D]

open Filter Topology MeasureTheory

def delta (ρ : Op (A × S × B)) (t : ℝ) := cmi (cut (edgePower ρ t))

variable {ρ : Op (A × S × B)}

theorem delta_cont (h : State ρ) : Continuous (delta ρ) :=
  info_cont (edgePower_time h) (edgePower_unit h)

theorem delta_state (h : State ρ) (t : ℝ) : State (cut (edgePower ρ t)) :=
  cut_state (edgePower_unit h t)

theorem delta_limit {f : ℝ → Op (A × S × B)} (h : State ρ)
    (hf : Tendsto f (𝓝[>] 0) (𝓝 ρ)) (hs : ∀ᶠ x in 𝓝[>] (0:ℝ), State (f x)) :
    Tendsto (fun x => ∫ t, delta (f x) t ∂edgeLaw) (𝓝[>] 0) (𝓝 (∫ t, delta ρ t ∂edgeLaw)) := by
  refine tendsto_integral_filter_of_dominated_convergence
    (fun _ => 2 * Real.log (Fintype.card (A × A))) ?_ ?_ (integrable_const _) ?_
  · exact hs.mono fun x hx => (delta_cont hx).aestronglyMeasurable
  · filter_upwards [hs] with x hx
    apply Eventually.of_forall
    intro t
    unfold delta
    ·
      rw [Real.norm_of_nonneg (delta_state hx t).cmi_nonneg]
      exact (delta_state hx t).cmi_upper
  · apply Eventually.of_forall
    intro t
    have ht := state_limit h (edgePower_cont t) hf hs
    exact state_limit (delta_state h t) cmi_continuousOn (cut_cont.continuousAt.tendsto.comp ht)
      (hs.mono fun _ hx => delta_state hx t)

theorem factor_pos : 0 < factor := by
  unfold factor
  have := stripConstant_pos
  positivity

/-- Doubling estimate of §6, including nonfaithful states. -/
theorem doubling (h : State ρ) :
    (∫ t, delta ρ t ∂edgeLaw) ≤
      factor * (1 + Real.log (Fintype.card A)) * cmi ρ ^ (3/8 : ℝ) := by
  obtain ⟨f,hf,hs⟩ := faithful_path h
  have ht := hs.mono fun _ hx => hx.1
  have hc := state_limit h cmi_continuousOn hf ht
  apply le_of_tendsto_of_tendsto (delta_limit h hf ht)
    (tendsto_const_nhds.mul (hc.rpow_const (Or.inr (by norm_num : (0:ℝ) ≤ 3/8))))
  filter_upwards [hs] with x hx
  change (∫ t, delta (f x) t ∂edgeLaw) ≤
    factor * (1 + Real.log (Fintype.card A)) * cmi (f x) ^ (3/8 : ℝ)
  simp only [delta,edgePower_faithful hx.2]
  exact faithful hx.1 hx.2

end DoubleCut
end Barrier

