import Barrier.BlockDisk
noncomputable section
open Matrix MeasureTheory Filter Topology NormedSpace
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
open TwoD TwoD.B
namespace Barrier.Block
open Propagation Schatten SquareTrace
set_option linter.unusedSectionVars false
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S} {h : Interaction d}
variable {P Q X F : Finset S} {A B T V : Alg d} {a : Bounds} {β u v c b r t : ℝ}
variable {φ : Alg d →L[ℂ] ℂ} {n k : ℕ}

namespace Circuit
variable {q : Circuit d} {z s : ℂ}

def gap (q : Circuit d) (s z : ℂ) := q.relative s z - flow q.full (z-s)

theorem gap_eq (q : Circuit d) (s z : ℂ) :
    q.gap s z = flow q.full (z-s) * (q.back z - 1) := by
  rw [gap,q.split,Matrix.mul_sub,Matrix.mul_one]

theorem gap_deriv (q : Circuit d) (s z : ℂ) :
    HasDerivAt (q.gap s) (q.full * q.gap s z + flow q.full (z-s) * deriv q.back z) z := by
  have hf : HasDerivAt (fun w => flow q.full (w-s)) (q.full*flow q.full (z-s)) z := by
    simpa [Function.comp_def,flow] using
      (hasDerivAt_exp_smul_const' q.full (z-s)).scomp z ((hasDerivAt_id' z).sub_const s)
  rw [show q.gap s = fun w => flow q.full (w-s) * (q.back w - 1) from funext (q.gap_eq s)]
  rw [← Matrix.mul_assoc]
  exact hf.mul ((q.back_deriv z).differentiableAt.hasDerivAt.sub_const _)

theorem gap_bounds (hh : q.full.IsHermitian) (hs : (z-s).re = 0)
    (hb : Close q.back z b r) :
    ‖q.gap s z‖ ≤ 2*b*r ∧ ‖deriv (q.gap s) z‖ ≤ ‖q.full‖*(2*b*r)+2*b := by
  have := config_ne d
  have hu := CStarRing.norm_of_mem_unitary (flow_unitary hh hs)
  have hg : ‖q.gap s z‖ ≤ 2*b*r := by
    rw [gap_eq]
    exact (norm_mul_le _ _).trans (by rw [hu,one_mul]; exact hb.distance.norm)
  refine ⟨hg,?_⟩
  rw [(q.gap_deriv s z).deriv]
  apply (norm_add_le _ _).trans
  exact add_le_add ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hg (norm_nonneg _)))
    ((norm_mul_le _ _).trans (by rw [hu,one_mul]; exact hb.slope.norm))

def point (t v : ℝ) : ℂ := t + (-2*(t:ℂ)*Complex.I)*v

theorem point_deriv (t v : ℝ) : HasDerivAt (point t) (-2*(t:ℂ)*Complex.I) v := by
  unfold point
  simpa using ((Complex.ofRealCLM.hasDerivAt (x := v)).const_mul
    (-2*(t:ℂ)*Complex.I)).const_add (t:ℂ)

theorem slope_norm (t : ℝ) : ‖-2*(t:ℂ)*Complex.I‖ = 2*|t| := by simp

theorem point_norm (t v : ℝ) : ‖point t v‖ ≤ |t| + (2*|t|)*|v| := by
  apply (norm_add_le _ _).trans_eq
  rw [norm_mul,slope_norm, Complex.norm_real, Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]


theorem Close.along {f : ℂ → Alg d} (hb : Close f (point t v) b r)
    (hf : DifferentiableAt ℂ f (point t v)) :
    ProductBound (deriv (fun u => (f ∘ point t) u - 1) v) (2*|t| *(2*b)) := by
  rw [((hf.hasDerivAt.scomp v (point_deriv t v)).sub_const 1).deriv]
  rw [← slope_norm]
  exact hb.slope.smul _

theorem segment (hh : q.full.IsHermitian) (hb : Close q.back (point t v) b r) :
    ‖q.gap t (point t v)‖ ≤ 2*b*r ∧
    ‖deriv (q.gap t ∘ point t) v‖ ≤ 2*|t| *(‖q.full‖*(2*b*r)+2*b) := by
  obtain ⟨hg,hd⟩ := gap_bounds (s := (t:ℂ)) hh (by simp [point]) hb
  refine ⟨hg,?_⟩
  rw [((q.gap_deriv t (point t v)).differentiableAt.hasDerivAt.scomp v
    (point_deriv t v)).deriv,norm_smul,slope_norm]
  exact mul_le_mul_of_nonneg_left hd (by positivity)

end Circuit

end Barrier.Block


