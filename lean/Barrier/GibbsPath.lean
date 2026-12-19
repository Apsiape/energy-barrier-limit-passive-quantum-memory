import Barrier.RotorChannel
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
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

theorem fixed_dual {M : Op S → Op S} {D : SuperC S}
    (hD : TraceDual M D) (hg : GibbsStationary β H M) :
    D (gibbs β H) = 0 := by
  apply Multi.trace_ext
  intro Z
  rw [hD,hg,Matrix.zero_mul,trace_zero]

theorem constant_after {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (ev : E →L[ℝ] F)
    {f : ℝ → E} (h : u ≤ v)
    (ha : AbsolutelyContinuousOnInterval f u v)
    (hd : ∀ᵐ t ∂volume.restrict (Ioo u v),
      ∃ D, HasDerivAt f D t ∧ ev D = 0) : ev (f u) = ev (f v) := by
  have hc : AbsolutelyContinuousOnInterval (ev ∘ f) u v :=
    ev.lipschitzWith.comp_absolutelyContinuousOnInterval ha
  have he : ∀ᵐ t ∂volume, t ∈ uIcc u v → HasDerivAt (ev ∘ f) 0 t := by
    rw [uIcc_of_le h,← ae_restrict_iff' measurableSet_Icc,
      ← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    filter_upwards [hd] with t ht
    obtain ⟨D,hD,hW⟩ := ht
    rw [← hW]
    exact ev.hasFDerivAt.comp_hasDerivAt _ hD
  obtain ⟨c,hc⟩ := hc.const_of_ae_hasDerivAt_zero he
  exact (hc u left_mem_uIcc).trans (hc v right_mem_uIcc).symm

theorem constant_state {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    {f : ℝ → E →L[ℂ] E} {W : E} (h : u ≤ v)
    (ha : AbsolutelyContinuousOnInterval f u v)
    (hd : ∀ᵐ t ∂volume.restrict (Ioo u v),
      ∃ D : E →L[ℂ] E, HasDerivAt f D t ∧ D W = 0) : f u W = f v W := by
  let ev := (ContinuousLinearMap.apply ℂ E W).restrictScalars ℝ
  exact constant_after ev (f := f) h ha hd

theorem stationary (hP : Evolves (fun t => L t) P)
    (hg : ∀ᵐ t ∂volume.restrict (Ici (0:ℝ)), GibbsStationary β H (L t))
    (hu : 0 ≤ u) (hv : u ≤ v) : P v u (gibbs β H) = gibbs β H := by
  have hh : ∀ᵐ t ∂volume.restrict (Ioo u v),
      ∃ D : SuperC S, HasDerivAt (P v) D t ∧ D (gibbs β H) = 0 := by
    have hg' := ae_restrict_of_ae_restrict_of_subset
      (show Ioo u v ⊆ Ici 0 from fun _ h => hu.trans h.1.le) hg
    filter_upwards [hP.backward u v hu hv,hg'] with t ht hs
    obtain ⟨A,hA,hd⟩ := ht
    refine ⟨_,hd,?_⟩
    change -(P v t (A (gibbs β H))) = 0
    rw [fixed_dual hA hs,map_zero,neg_zero]
  have he := constant_state hv (hP.backwardAC u v hu hv) hh
  rw [hP.initial v (hu.trans hv)] at he
  exact he

end Barrier.Production

