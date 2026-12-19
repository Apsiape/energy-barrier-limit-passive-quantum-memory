import Barrier.BlockBridge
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

structure Circuit (d : Sites S) where
  full : Alg d
  cut : Alg d
  band : Alg d
  thin : Alg d
  balance : full - cut = band - thin

namespace Circuit

def transform (q : Circuit d) (z : ℂ) := flow q.cut z * link q.thin q.band z
def error (q : Circuit d) (z : ℂ) := link q.band q.thin z * link q.cut q.full z
def back (q : Circuit d) (z : ℂ) := link q.full q.cut z * link q.thin q.band z

def post (q : Circuit d) (z : ℂ) :=
  (turn q.band (-z)).comp (turn q.thin z)

def generator (q : Circuit d) (z : ℂ) :=
  q.post z (cKick q.cut (-z) (q.full-q.cut) - cKick q.thin (-z) (q.full-q.cut))

theorem error_zero (q : Circuit d) : q.error 0 = 1 := by simp [error,link]
theorem back_zero (q : Circuit d) : q.back 0 = 1 := by simp [back,link]

theorem inverse (q : Circuit d) (z : ℂ) : q.error z * q.back z = 1 := by
  rw [error,back,Matrix.mul_assoc,← Matrix.mul_assoc (link q.cut q.full z),link_swap,
    one_mul,link_swap]

theorem inverse' (q : Circuit d) (z : ℂ) : q.back z * q.error z = 1 := by
  rw [error,back,Matrix.mul_assoc,← Matrix.mul_assoc (link q.thin q.band z),link_swap,
    one_mul,link_swap]

theorem error_deriv (q : Circuit d) (z : ℂ) :
    HasDerivAt q.error (q.generator z * q.error z) z := by
  convert! (link_deriv q.band q.thin z).mul (link_deriv q.cut q.full z) using 1
  rw [generator,post,ContinuousLinearMap.comp_apply,map_sub,map_sub,error,Matrix.sub_mul]
  simp only [turn_apply,turn_cancel]
  rw [← Matrix.mul_assoc (link q.band q.thin z) (cKick q.cut (-z) _),
    link_push q.band q.thin (cKick q.cut (-z) _)]
  rw [show q.thin-q.band = -(q.full-q.cut) by rw [q.balance,neg_sub]]
  simp only [cKick, Matrix.mul_neg,Matrix.neg_mul, Matrix.mul_assoc]
  abel

end Circuit

end Barrier.Block


