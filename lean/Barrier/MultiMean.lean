import Barrier.MultiGap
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

open Block Propagation
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
variable {H η ξ : Alg d} {B₀ : Block.Circuit d} {m T₀ : ℝ}

def mean (η H : Alg d) (s : ℝ) (ν : Measure ℝ) :=
  ∫ v, sqr η (phase H s v) ∂ν

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]

theorem phase_cont (H : Alg d) (s : ℝ) : Continuous (phase H s) := by
  rw [phase_eq]
  refine Continuous.comp ?_ (continuous_iff_continuousAt.mpr fun v =>
    (Circuit.point_deriv s v).continuousAt)
  have hh (z : ℂ) : HasDerivAt (fun w => flow H (w-s)) (H*flow H (z-s)) z := by
    simpa [Function.comp_def,flow] using
      (hasDerivAt_exp_smul_const' H (z-s)).scomp z ((hasDerivAt_id' z).sub_const (s:ℂ))
  exact continuous_iff_continuousAt.mpr fun z => (hh z).continuousAt

theorem phase_integrable (η : Alg d) (hh : H.IsHermitian) (s : ℝ) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] : Integrable (fun v => sqr η (phase H s v)) ν := by
  have := config_ne d
  refine (integrable_const ‖η‖).mono'
    (sqr_cont η (phase_cont H s)).aestronglyMeasurable (Eventually.of_forall fun v => ?_)
  have hu := phase_unit hh s v
  apply (norm_mul_le _ _).trans
  rw [CStarRing.norm_of_mem_unitary hu,mul_one]
  apply (norm_mul_le _ _).trans
  rw [CStarRing.norm_of_mem_unitary (adj_unitary hu),one_mul]

theorem mean_state (h : State η) (hh : H.IsHermitian) (s : ℝ) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] : State (mean η H s ν) := by
  refine ⟨(integral_nonneg fun _ => sqr_nonneg h.1 _).posSemidef,?_⟩
  change trCLM _ (∫ v, sqr η (phase H s v) ∂ν) = _
  rw [← ContinuousLinearMap.integral_comp_comm _ (phase_integrable η hh s ν)]
  have he (v : ℝ) : trCLM _ (sqr η (phase H s v)) = 1 := by
    change trace ((phase H s v)ᴴ * η * phase H s v) = 1
    rw [trace_mul_comm,← Matrix.mul_assoc,
      show phase H s v * (phase H s v)ᴴ = 1 from (phase_unit hh _ _).2,Matrix.one_mul,h.2]
  simp [he]

theorem mean_floor (h : r • (1:Alg d) ≤ η) (hh : H.IsHermitian) (s : ℝ) :
    r • (1:Alg d) ≤ mean η H s ν := by
  have hf (v : ℝ) : r • (1:Alg d) ≤ sqr η (phase H s v) := by
    have he := (sub_nonneg.mpr h).posSemidef.conjTranspose_mul_mul_same (phase H s v)
    rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,
      show (phase H s v)ᴴ * phase H s v = 1 from (phase_unit hh _ _).1] at he
    exact sub_nonneg.mp he.nonneg
  simpa [mean] using integral_mono (integrable_const _) (phase_integrable η hh s ν) hf

end Barrier.Multi


