import Barrier.SchedulePhysical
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

open Thermal Thermal.Band Thermal.Visible LightCone
variable {μ : Micro} {L : ℕ} {periodic : Bool} {loc : S → Point μ L}
variable {R : Finset S} {ℓ : S → ℕ} {w m : ℕ} {i l : Fin h.count}
variable {I J : Finset (Fin h.count)}

open Schedule
variable {M s : ℝ} {G : Alg d}

def bill (μ : Micro) (n w : ℕ) :=
  2*price μ n w*Circuit.radius (uniformBounds μ) + orderPrice μ n w

theorem price_nn (μ : Micro) (n w : ℕ) : 0 ≤ price μ n w :=
  Circuit.charge_nn _ _ _

theorem exp_charge (hc : 0 ≤ c) (hb : 0 ≤ b) (hs : c+b ≤ 1) :
    (1+c)*Real.exp b-1 ≤ 2*(c+b) := by
  apply le_trans (b := Real.exp (c+b)-1)
  · rw [Real.exp_add]
    gcongr
    linarith [Real.add_one_le_exp c]
  have he := convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ (1:ℝ))
    (show 0 ≤ 1-(c+b) by linarith) (add_nonneg hc hb) (by ring)
  simp only [smul_eq_mul,mul_zero,mul_one,zero_add,Real.exp_zero] at he
  linarith [mul_le_mul_of_nonneg_left Real.exp_one_lt_three.le (add_nonneg hc hb)]

def inverseQ (q : Circuit d) (s v : ℝ) :=
  q.error (Circuit.point s v) * flow q.full (-(Circuit.point s v - s))

theorem inverseQ_ok (q : Circuit d) (s v : ℝ) :
    q.relative s (Circuit.point s v) * inverseQ q s v = 1 ∧
    inverseQ q s v * q.relative s (Circuit.point s v) = 1 :=
  ⟨q.right_inverse _ _, q.left_inverse _ _⟩

def phase (H : Alg d) (s v : ℝ) := flow H (((-2*s*v:ℝ):ℂ)*Complex.I)

theorem translated (q : Circuit d) (hh : q.full.IsHermitian) (hG : G.IsHermitian)
    (s u t : ℝ) :
    inverseQ q s (u+t) * flow (q.full+G) ((((1-2*s)*t:ℝ):ℂ)*Complex.I) * phase q.full s u =
    q.error (Circuit.point s (u+t)) * (shifts q.full G s u t)ᴴ := by
  rw [inverseQ,phase,shifts_adj hh hG]
  have hz : -(Circuit.point s (u+t) - (s:ℂ)) = ((2*s*(u+t):ℝ):ℂ)*Complex.I := by
    unfold Circuit.point
    push_cast
    ring
  rw [hz,Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_assoc]

end Barrier.Block


