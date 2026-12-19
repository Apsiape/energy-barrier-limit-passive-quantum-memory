import Barrier.BlockODE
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

variable {z : ℂ}

def link (A B : Alg d) (z : ℂ) := flow A (-z) * flow B z

theorem flow_cancel (A : Alg d) (z : ℂ) : flow A z * flow A (-z) = 1 := by
  rw [← flow_add,add_neg_cancel,flow_zero]

theorem flow_cancel' (A : Alg d) (z : ℂ) : flow A (-z) * flow A z = 1 := by
  rw [← flow_add,neg_add_cancel,flow_zero]

theorem link_swap (A B : Alg d) (z : ℂ) : link A B z * link B A z = 1 := by
  rw [link,link,Matrix.mul_assoc,← Matrix.mul_assoc (flow B z),flow_cancel,one_mul,flow_cancel']

theorem link_deriv (A B : Alg d) (z : ℂ) :
    HasDerivAt (link A B) (cKick A (-z) (B-A) * link A B z) z := by
  have h₁ : HasDerivAt (fun w => flow A (-w)) (-(flow A (-z) * A)) z := by
    simpa [Function.comp_def,flow] using
      (hasDerivAt_exp_smul_const A (-z)).scomp z (hasDerivAt_id' z).neg
  have h₂ : HasDerivAt (flow B) (B*flow B z) z := hasDerivAt_exp_smul_const' _ _
  convert! h₁.mul h₂ using 1
  rw [cKick,neg_neg,link,Matrix.mul_assoc,← Matrix.mul_assoc (flow A z),flow_cancel,one_mul]
  noncomm_ring

theorem link_push (A B T : Alg d) (z : ℂ) :
    link A B z * T = cKick A (-z) (cKick B z T) * link A B z := by
  simp only [cKick,link,neg_neg,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (flow A z),flow_cancel,one_mul,flow_cancel',mul_one]

theorem turn_cancel (A T : Alg d) (z : ℂ) : cKick A z (cKick A (-z) T) = T := by
  simp only [cKick,neg_neg, Matrix.mul_assoc]
  rw [flow_cancel,mul_one,← Matrix.mul_assoc,flow_cancel,one_mul]

end Barrier.Block


