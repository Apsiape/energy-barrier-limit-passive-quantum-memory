import Barrier.EdgeMean

noncomputable section
open Set Filter Topology MeasureTheory Matrix TwoD
open scoped Real ComplexOrder
namespace Barrier
set_option linter.unusedSectionVars false

def stripConstant := 2 * Real.cosh π ^ 2 / π

theorem stripConstant_pos : 0 < stripConstant :=
  div_pos (mul_pos (by norm_num) (pow_pos (Real.cosh_pos π) _)) Real.pi_pos

theorem edgePoint_cont : Continuous edgePoint := by
  have he : edgePoint = Strip.line (1/2) :=
    funext fun t => (Complex.ext (Strip.line_re _ t) (Strip.line_im _ t)).symm
  rw [he]
  unfold Strip.line
  fun_prop

variable {A S B : Type} [Fintype A] [Fintype S] [Fintype B]
  [DecidableEq A] [DecidableEq S] [DecidableEq B]

theorem OrderTrace.mean {X Y : ℝ → Op A} {x : ℝ} {f : ℂ → ℂ}
    (h : OrderTrace X Y x f) (hu : ∀ t, hsSq (X t) = 1) (hx : 0 ≤ x) :
    Continuous (fun t => hsSq (X t - Y t)) ∧
    (∫ t, hsSq (X t - Y t) ∂edgeLaw) ≤ stripConstant * x := by
  have he (t) : hsSq (X t - Y t) = 2 * (1 - (f (edgePoint t)).re) := by
    rw [h.edge]
    exact unit_hs_gap (hu t) (h.norm t)
  have hr (t) : 0 ≤ 1 - (f (edgePoint t)).re := by
    have hh : 0 ≤ hsSq (X t - Y t) := overlap_nonneg _
    rw [he] at hh
    linarith
  simp_rw [he]
  constructor
  · exact continuous_const.mul (continuous_const.sub
      (Complex.continuous_re.comp (h.holo.continuous.comp edgePoint_cont)))
  rw [edgeLaw_integral, intervalIntegral.integral_const_mul,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  apply (Strip.average h.holo h.origin h.slope h.bound hx
    (fun z hz => (Complex.re_le_norm _).trans (h.left z hz)) hr).trans_eq
  unfold stripConstant
  ring

/-- Both squared errors have bounded uniform mean, with one absolute constant. -/
theorem mean_orders {ρ : Op (A × S × B)} (h : State ρ) (hp : ρ.PosDef) :
    (∫ t, hs (mpow ρ (edgePoint t) - forwardOrder ρ t) ^ 2 ∂edgeLaw) ≤ stripConstant * cmi ρ ∧
    (∫ t, hs (mpow ρ (edgePoint t) - backwardOrder ρ t) ^ 2 ∂edgeLaw) ≤ stripConstant * cmi ρ := by
  have he (X : Op (A × S × B)) : hs X ^ 2 = hsSq X :=
    Real.sq_sqrt (overlap_nonneg X)
  simp_rw [he]
  exact ⟨((forward_trace h hp).mean (mpow_unit h hp) h.cmi_nonneg).2,
    ((backward_trace h hp).mean (mpow_unit h hp) h.cmi_nonneg).2⟩

theorem edge_rpow {f : ℝ → ℝ} (hc : Continuous f) (hn : ∀ t, 0 ≤ f t)
    {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) :
    (∫ t, f t ^ p ∂edgeLaw) ≤ (∫ t, f t ∂edgeLaw) ^ p := by
  have hh : Continuous (fun x : ℝ => x ^ p) := continuous_id.rpow_const (fun _ => .inr hp)
  exact (Real.concaveOn_rpow hp hu).le_map_integral hh.continuousOn isClosed_Ici
    (Eventually.of_forall hn) (edgeLaw_integrable hc) (edgeLaw_integrable (hh.comp hc))

end Barrier

