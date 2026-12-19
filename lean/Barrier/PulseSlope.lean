import Barrier.Pulse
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

variable {ρ : Op S} {M : SuperC S}

theorem response_diff (hk : K.IsHermitian) (hρ : State ρ) (M : SuperC S) :
    Differentiable ℂ (response K ρ M) := by
  let := hρ.inhabited
  exact (differentiable_const (1:ℂ)).add ((trCLM S).differentiable.comp
    ((((strip_flank hk ρ).holo.mul (M.differentiable.comp (strip_pulse hk ρ).holo)).mul
      (strip_half hk.neg).holo).const_mul ρ))

theorem response_zero (h : M 1 = 0) (K ρ : Op S) : response K ρ M 0 = 1 := by
  simp [response,pulse,mpow,h]

theorem response_deriv (hk : K.IsHermitian) (hρ : State ρ) (hm : M 1 = 0) :
    HasDerivAt (response K ρ M) (trace (ρ * M (QIT.mlog ρ + K))) 0 := by
  let := hρ.inhabited
  have hp := strip_pulse hk ρ
  have hf := strip_flank hk ρ
  have hg := strip_half hk.neg
  have hd := (trCLM S).hasFDerivAt.comp_hasDerivAt (0:ℂ)
    (((hf.slope.mul (M.hasFDerivAt.comp_hasDerivAt _ hp.slope)).mul hg.slope).const_mul ρ)
  simpa only [Pi.mul_apply,Function.comp_apply,hp.origin,hf.origin,zero_div,flow_zero,hm,
    Matrix.mul_zero,Matrix.zero_mul,Matrix.mul_one,Matrix.one_mul,add_zero,zero_add]
    using! hd.const_add (1:ℂ)

theorem response_bound (hk : K.IsHermitian) (hρ : State ρ) (M : SuperC S) :
    ∃ b : ℝ, ∀ z ∈ Strip.band, ‖response K ρ M z‖ ≤ b := by
  let := hρ.inhabited
  obtain ⟨b,hb⟩ := (strip_flank hk ρ).bound
  obtain ⟨c,hc⟩ := (strip_pulse hk ρ).bound
  obtain ⟨d,hd⟩ := (strip_half hk.neg).bound
  refine ⟨1+b*(‖M‖*c)*d,fun z hz => ?_⟩
  apply (norm_add_le _ _).trans
  refine add_le_add norm_one.le ((hρ.trace_test _).trans ?_)
  have hb' := hb z hz
  have hc' := (M.le_of_opNorm_le (le_refl _) (pulse K ρ z)).trans
    (mul_le_mul_of_nonneg_left (hc z hz) (norm_nonneg _))
  have he := (norm_mul_le _ _).trans
    (mul_le_mul hb' hc' (norm_nonneg _) ((norm_nonneg _).trans hb'))
  exact (norm_mul_le _ _).trans
    (mul_le_mul he (hd z hz) (norm_nonneg _) ((norm_nonneg _).trans he))


end Barrier.Production

