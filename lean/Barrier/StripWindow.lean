import Barrier.GaussBoundary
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

open Metric

theorem window_deriv {F : ℝ → ℂ → ℂ} (ha : 0 < mass a) (hf : Continuous F.uncurry)
    (hd : ∀ x, Differentiable ℂ (F x)) (z : ℂ) :
    Integrable (fun x => deriv (F x) z) (window a) ∧
    HasDerivAt (fun w => ∫ x, F x w ∂window a) (∫ x, deriv (F x) z ∂window a) z := by
  have := window_prob ha
  have hc (w : ℂ) : Continuous (fun x => F x w) :=
    hf.comp (continuous_id.prodMk continuous_const)
  obtain ⟨K,hK⟩ := ((isCompact_Icc (a := -a) (b := a)).prod (isCompact_closedBall z 2)
    ).exists_bound_of_continuousOn hf.continuousOn
  apply hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun w x => F x w) (F' := fun w x => deriv (F x) w)
    (ball_mem_nhds z zero_lt_one)
    (Eventually.of_forall fun w => (hc w).aestronglyMeasurable)
    (window_int (hc z) ha) _ _ (integrable_const K)
  · exact Eventually.of_forall fun x w _ => (hd x w).hasDerivAt
  · exact ((measurable_deriv_with_param hf).comp (measurable_id.prodMk measurable_const)
      ).aestronglyMeasurable
  · filter_upwards [window_ae a] with x hx
    intro w hw
    apply (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
      zero_lt_one (hd x).diffContOnCl (C := K) ?_).trans_eq (div_one _)
    intro p hp
    apply hK (x,p)
    refine ⟨abs_le.mp hx, mem_closedBall.mpr ?_⟩
    linarith [dist_triangle p w z,mem_sphere.mp hp,mem_ball.mp hw]


end Barrier.Multi


