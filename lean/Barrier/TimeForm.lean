import Barrier.Sech

noncomputable section
open Matrix TwoD MeasureTheory Set Filter
open scoped Matrix.Norms.L2Operator Classical ComplexOrder MatrixOrder
namespace Barrier.Example
set_option linter.unusedSectionVars false
variable {ι S : Type} [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S]

variable {d : Sites S}

theorem time_kernel {a : ℝ} (ha : 0 < a) (β : ℝ) (A X : Op ι) (l v : ℝ) :
    kernel (.time a ha) β 0 A X l v =
      (kms (G β 0) (bracket A X) (bracket A X)).re * TimeWindow.kernel 1 v := by
  have he : tilt (.time a ha) β (0 : Op ι) A l = A := by
    simp [tilt,adCalc,mult,NormedSpace.exp_zero]
  have hr (Y : Op ι) : rotation 0 v Y = Y := by
    change NormedSpace.exp ((Complex.I * v) • (0 : Op ι)) * Y *
      NormedSpace.exp ((-(Complex.I * v)) • (0 : Op ι)) = Y
    simp [NormedSpace.exp_zero]
  simp [kernel,he,hr,TimeWindow.kernel,div_eq_mul_inv]

theorem time_integral {a : ℝ} (ha : 0 < a) (β : ℝ) (A X : Op ι) (l : ℝ) :
    (∫ v, kernel (.time a ha) β 0 A X l v) =
      1/2 * (kms (G β 0) (bracket A X) (bracket A X)).re := by
  have hz : (∫ t : ℝ, (TimeWindow.kernel 1 t : ℂ)) = (2:ℂ)⁻¹ := by
    simpa using TimeWindow.sech 1 one_pos 0
  rw [integral_complex_ofReal (f := TimeWindow.kernel 1)] at hz
  have he : (∫ t : ℝ, TimeWindow.kernel 1 t) = 1/2 := by
    apply Complex.ofReal_injective
    rw [hz]
    norm_num
  simp_rw [time_kernel ha,integral_const_mul,he,mul_comm (1/2:ℝ)]

theorem time_law {a : ℝ} (ha : 0 < a) : IsProbabilityMeasure (labelLaw (.time a ha)) := by
  constructor
  simp [labelLaw,Measure.smul_apply,Real.volume_Icc]
  norm_num
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

theorem time_finite {a : ℝ} (ha : 0 < a) (β : ℝ) (F : Tests d) :
    FormFinite (.time a ha) β 0 F := by
  have := time_law ha
  intro X x j
  constructor
  · apply ae_of_all
    intro l
    change Integrable (fun v => kernel (.time a ha) β 0 (letter F x j) X l v)
    simp_rw [time_kernel ha]
    exact (TimeWindow.kernel_int 1 one_pos).const_mul _
  · simp_rw [time_integral ha]
    exact integrable_const _

end Barrier.Example

namespace Barrier

theorem Nontriviality : Nontriviality_statement := by
  intro S _ _ d F β a _ ha
  have := Example.time_law ha
  refine ⟨Example.time_finite ha β F,fun X => ?_⟩
  simp only [dissipation,Example.time_integral ha,integral_const,probReal_univ,one_smul,
    Finset.mul_sum]

end Barrier


