import Barrier.FreeShift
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

theorem choose_instant {f : ℝ → ℝ} (ht : 0 < T)
    (ha : AbsolutelyContinuousOnInterval f 0 T)
    {Q : ℝ → Prop} (hq : ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) T), Q t) :
    ∃ t ∈ Ioo (0:ℝ) T, Q t ∧ -deriv f t ≤ (f 0 - f T) / T := by
  let μ := volume.restrict (Ioc (0:ℝ) T)
  have hm : μ.real Set.univ = T := by
    simp [μ,Measure.real,Real.volume_Ioc,ENNReal.toReal_ofReal ht.le]
  have hn : μ ≠ 0 := by
    intro hz
    rw [hz] at hm
    simp [Measure.real] at hm
    exact ht.ne hm
  have hh : ∀ᵐ t ∂μ, t ∈ Ioo (0:ℝ) T ∧ Q t := by
    unfold μ
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact (ae_restrict_mem measurableSet_Ioo).and hq
  have hi : Integrable (deriv f) μ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mp ha.intervalIntegrable_deriv
  obtain ⟨t,hg,hl⟩ := exists_notMem_null_average_le hn hi (ae_iff.mp hh)
  obtain ⟨h₁,h₂⟩ := not_not.mp hg
  refine ⟨t,h₁,h₂,?_⟩
  have he : ∫ t, deriv f t ∂μ = f T - f 0 := by
    rw [← ha.integral_deriv_eq_sub,intervalIntegral.integral_of_le ht.le]
  rw [MeasureTheory.average_eq,hm,he,smul_eq_mul] at hl
  rw [div_eq_inv_mul,mul_sub]
  rw [mul_sub] at hl
  linarith

end Barrier.Production

