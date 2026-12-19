import Barrier.StripSmall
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

open Complex.HadamardThreeLines Metric
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {φ ψ : ℂ → E} {z : ℂ} {x y : ℝ}


variable [CompleteSpace E]

theorem slope_bound (hd : DifferentiableOn ℂ φ (ball 0 r)) (hr : 0 < r)
    (hb : ∀ z ∈ ball (0:ℂ) r, ‖φ z‖ ≤ p) (hz : z ∈ ball (0:ℂ) r) :
    ‖dslope φ 0 z‖ ≤ (2*p)/r := by
  apply Complex.norm_dslope_le_div_of_mapsTo_ball hd _ hz
  intro w hw
  rw [mem_closedBall,dist_eq_norm_sub]
  exact (norm_sub_le _ _).trans ((add_le_add (hb w hw)
    (hb _ (mem_ball_self hr))).trans_eq (two_mul p).symm)

theorem taylor (hd : Differentiable ℂ φ) (hr : 0 < r)
    (hb : ∀ z ∈ ball (0:ℂ) r, ‖φ z‖ ≤ p) (hz : ‖z‖ < r) :
    ‖φ z - φ 0 - z • deriv φ 0‖ ≤ ‖z‖^2 * (4*p/r^2) := by
  have h₂ := slope_bound ((Complex.differentiableOn_dslope
    (ball_mem_nhds (0:ℂ) hr)).mpr hd.differentiableOn) hr (fun w hw => slope_bound hd.differentiableOn hr hb hw)
    (z := z) (by simpa using hz)
  have he : φ z - φ 0 - z • deriv φ 0 = z • z • dslope (dslope φ 0) 0 z := by
    have h := sub_smul_dslope (dslope φ 0) 0 z
    have h' := sub_smul_dslope φ 0 z
    rw [sub_zero,dslope_same] at h
    rw [sub_zero] at h'
    rw [h,smul_sub,h']
  rw [he,norm_smul,norm_smul]
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h₂ (norm_nonneg _)) (norm_nonneg _)).trans_eq
  ring


end Barrier.Multi


