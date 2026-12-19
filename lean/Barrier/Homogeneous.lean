import Statements
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.ContDiff.Deriv

noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Classical
/- Adapted from square-tori LaneD/Nonvacuity. -/
open TwoD
namespace Barrier.Example

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {S : Type} [Fintype S] [DecidableEq S] {e : Sites S}
set_option linter.unusedSectionVars false

def homogeneous (A : SuperC ι) : Propagator ι :=
  fun v u => NormedSpace.exp ((v-u) • A)

variable {E : Type} [NormedRing E] [NormedAlgebra ℝ E] [CompleteSpace E]

theorem smooth_flow (A : E) :
    ContDiff ℝ 1 (fun t : ℝ => NormedSpace.exp (t • A)) := by
  have hd := differentiable_exp_smul_const ℝ A
  refine contDiff_one_iff_deriv.mpr ⟨hd, ?_⟩
  have he : deriv (fun t : ℝ => NormedSpace.exp (t • A)) =
      fun t => NormedSpace.exp (t • A) * A :=
    funext fun t => (hasDerivAt_exp_smul_const A t).deriv
  rw [he]
  exact hd.continuous.mul continuous_const

theorem forward_exp (A : E) (u t : ℝ) :
    HasDerivAt (fun v : ℝ => NormedSpace.exp ((v-u) • A)) (A * NormedSpace.exp ((t-u) • A)) t := by
  simpa only [Function.comp_def, one_smul] using
    (hasDerivAt_exp_smul_const' A (t-u)).scomp t ((hasDerivAt_id' t).sub_const u)

theorem backward_exp (A : E) (v t : ℝ) :
    HasDerivAt (fun u : ℝ => NormedSpace.exp ((v-u) • A)) (-(NormedSpace.exp ((v-t) • A) * A)) t := by
  simpa only [Function.comp_def, neg_smul, one_smul] using
    (hasDerivAt_exp_smul_const A (v-t)).scomp t ((hasDerivAt_id' t).const_sub v)

theorem evolves_const {L : Op ι → Op ι} {A : SuperC ι} (h : TraceDual L A) :
    Evolves (fun _ => L) (homogeneous A) := by
  refine ⟨fun u _ => ?_, fun u v _ _ => ?_, fun u v _ _ => ?_,
    fun u v _ _ => ae_of_all _ fun t => ⟨A,h,?_⟩, fun u v _ _ => ae_of_all _ fun t => ⟨A,h,?_⟩⟩
  · rw [homogeneous, sub_self, show (0:ℝ) • A = 0 from zero_smul ℝ A, NormedSpace.exp_zero]
  · exact ((smooth_flow A).comp (contDiff_id.sub contDiff_const)).contDiffOn.absolutelyContinuousOnInterval
  · exact ((smooth_flow A).comp (contDiff_const.sub contDiff_id)).contDiffOn.absolutelyContinuousOnInterval
  · exact forward_exp A u t
  · exact backward_exp A v t

theorem exp_add_times {F : Type} [NormedRing F] [NormedAlgebra ℝ F] [CompleteSpace F]
    (A : F) (r s t : ℝ) :
    NormedSpace.exp ((t-r) • A) = NormedSpace.exp ((t-s) • A) * NormedSpace.exp ((s-r) • A) := by
  have h : Commute ((t-s) • A) ((s-r) • A) :=
    ((Commute.refl A).smul_left _).smul_right _
  rw [← NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ) h,
    ← add_smul,sub_add_sub_cancel] <;>
    rw [NormedSpace.expSeries_radius_eq_top] <;> exact edist_lt_top _ _

theorem homogeneous_comp (A : SuperC ι) (r s t : ℝ) :
    homogeneous A t r = homogeneous A t s * homogeneous A s r := exp_add_times A r s t

end Barrier.Example


