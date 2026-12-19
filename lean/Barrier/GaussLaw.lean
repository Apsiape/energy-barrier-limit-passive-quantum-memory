import Barrier.NearUniform
noncomputable section
open Matrix TwoD TwoD.B Set MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier.Multi
open SquareTrace Schatten
set_option linter.unusedSectionVars false
variable {A B D : Type} [Fintype A] [Fintype B] [Fintype D]
  [DecidableEq A] [DecidableEq B] [DecidableEq D]
variable {ρ σ τ X Y T U V : Op A} {a b c u v s t p q r : ℝ}
variable {f g : ℝ → Op A}

def weight (x : ℝ) : ℝ := (Real.sqrt Real.pi)⁻¹ * Real.exp (-1 * x^2)

theorem weight_pos (x : ℝ) : 0 < weight x := by
  unfold weight
  positivity

theorem weight_meas : Measurable (fun x => ENNReal.ofReal (weight x)) :=
  (show Continuous weight by unfold weight; fun_prop).measurable.ennreal_ofReal

theorem weight_int : Integrable weight :=
  (integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1)).const_mul _

theorem weight_mass : (∫ x, weight x) = 1 := by
  unfold weight
  rw [integral_const_mul, integral_gaussian, div_one, inv_mul_cancel₀ (by positivity)]

def law : Measure ℝ := volume.withDensity (fun x => ENNReal.ofReal (weight x))

theorem law_apply {U : Set ℝ} (hu : MeasurableSet U) :
    law U = ENNReal.ofReal (∫ x in U, weight x) := by
  rw [law, withDensity_apply _ hu, ofReal_integral_eq_lintegral_ofReal weight_int.integrableOn
    (Eventually.of_forall fun x => (weight_pos x).le)]

instance lawProb : IsProbabilityMeasure law := by
  constructor
  rw [law_apply MeasurableSet.univ, setIntegral_univ, weight_mass, ENNReal.ofReal_one]

theorem law_int {g : ℝ → ℝ} (hg : Integrable g law) :
    Integrable (fun x => weight x * g x) := by
  simpa only [ENNReal.toReal_ofReal (weight_pos _).le, smul_eq_mul] using
    (integrable_withDensity_iff_integrable_smul' weight_meas
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mp hg

theorem law_eq (g : ℝ → ℝ) : (∫ x, g x ∂law) = ∫ x, weight x * g x := by
  rw [law, integral_withDensity_eq_integral_toReal_smul weight_meas
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (weight_pos _).le, smul_eq_mul]

def mass (a : ℝ) := law.real (Icc (-a) a)
def window (a : ℝ) := ProbabilityTheory.cond law (Icc (-a) a)

theorem window_prob (ha : 0 < mass a) : IsProbabilityMeasure (window a) := by
  apply ProbabilityTheory.cond_isProbabilityMeasure
  exact fun h => ha.ne' (by simp [mass,Measure.real,h])

theorem window_ae (a : ℝ) : ∀ᵐ x ∂window a, |x| ≤ a :=
  by
    unfold window ProbabilityTheory.cond
    apply Measure.ae_smul_measure
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact abs_le.mpr hx


end Barrier.Multi


