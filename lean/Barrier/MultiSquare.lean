import Barrier.ScheduleConclusion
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

def sqr (ρ X : Op A) := Xᴴ * ρ * X

theorem sqr_nonneg (h : ρ.PosSemidef) (X : Op A) : 0 ≤ sqr ρ X :=
  nonneg_iff_posSemidef.mpr (h.conjTranspose_mul_mul_same X)

theorem sqr_trace (h : State ρ) (X : Op A) :
    (trace (sqr ρ X)).re ≤ ‖X‖^2 := by
  rw [sqr,Matrix.mul_assoc,trace_mul_comm,Matrix.mul_assoc]
  apply (Complex.re_le_norm _).trans
  exact (h.trace_test _).trans ((norm_mul_le _ _).trans_eq
    (by rw [show ‖Xᴴ‖ = ‖X‖ from norm_star _,sq]))

def cross (ρ X Y : Op A) := Yᴴ * ρ * X + Xᴴ * ρ * Y

theorem cross_le (h : ρ.PosSemidef) (X Y : Op A) :
    cross ρ X Y ≤ sqr ρ X + sqr ρ Y := by
  rw [← sub_nonneg,show sqr ρ X+sqr ρ Y-cross ρ X Y = sqr ρ (X-Y) by
    simp only [sqr,cross,conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub]
    abel]
  exact sqr_nonneg h _

theorem sqr_deriv (ρ : Op A) (hf : HasDerivAt f Y t) :
    HasDerivAt (fun u => sqr ρ (f u)) (cross ρ (f t) Y) t :=
  (hf.star.mul_const ρ).mul hf

theorem sqr_cont (ρ : Op A) (hf : Continuous f) :
    Continuous (fun t => sqr ρ (f t)) :=
  (hf.star.mul continuous_const).mul hf

theorem cross_cont (ρ : Op A) (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun t => cross ρ (f t) (g t)) :=
  ((hg.star.mul continuous_const).mul hf).add ((hf.star.mul continuous_const).mul hg)

end Barrier.Multi


