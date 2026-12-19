import Barrier.BlockCircuit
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
variable {q : Circuit d} {z : ℂ}

theorem back_deriv (q : Circuit d) (z : ℂ) :
    HasDerivAt q.back (-(q.back z * q.generator z)) z := by
  have hb : DifferentiableAt ℂ q.back z :=
    (link_deriv q.full q.cut z).differentiableAt.mul (link_deriv q.thin q.band z).differentiableAt
  have h₁ := hb.hasDerivAt.mul (q.error_deriv z)
  have h₂ : HasDerivAt (fun z => q.back z * q.error z) 0 z := by
    simp_rw [q.inverse']
    exact hasDerivAt_const _ _
  have h₃ := congrArg (fun T : Alg d => T * q.back z) (h₁.unique h₂)
  simp only [Matrix.add_mul, Matrix.mul_assoc, q.inverse,Matrix.mul_one,Matrix.zero_mul] at h₃
  rw [← eq_neg_of_add_eq_zero_left h₃]
  exact hb.hasDerivAt

theorem estimates (hr : 0 ≤ r) (hb : 0 ≤ b) (hs : b*r ≤ 1/2)
    (hg : ∀ w, ‖w‖ ≤ r → ProductBound (q.generator w) b) (hz : ‖z‖ ≤ r) :
    (ProductBound (q.error z-1) (2*b*r) ∧ ProductBound (deriv q.error z) (2*b)) ∧
    (ProductBound (q.back z-1) (2*b*r) ∧ ProductBound (deriv q.back z) (2*b)) := by
  constructor
  · apply disk_stability hr (fun w => (q.error_deriv w).differentiableAt) q.error_zero hb hs _ hz
    intro M hM w hw
    rw [(q.error_deriv w).deriv]
    exact (hg w hw).mul (hM w hw) (hM w hw).nn
  · apply disk_stability hr (fun w => (q.back_deriv w).differentiableAt) q.back_zero hb hs _ hz
    intro M hM w hw
    rw [(q.back_deriv w).deriv,mul_comm b M]
    simpa using ((hM w hw).mul (hg w hw) hb).smul (-1)
end Circuit

end Barrier.Block


