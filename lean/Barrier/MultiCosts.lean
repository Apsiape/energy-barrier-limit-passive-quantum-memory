import Barrier.MultiLog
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

open Thermal Thermal.Visible Thermal.Band
variable {μ : Micro} {L : ℕ} {periodic : Bool} {loc : S → Point μ L}
variable {R : Finset S} {ℓ : S → ℕ} {w : ℕ} {h : Interaction d}

def factor (μ : Micro) (n : ℕ) := (n:ℝ)*(8*μ.z*termCost (uniformBounds μ))

def premium (μ : Micro) (n w : ℕ) (s m : ℝ) :=
  translateCost s m (2*width μ w) +
    (factor μ n)^2 * gapCost s m (2*width μ w) 1 (Circuit.radius (uniformBounds μ))

theorem gapCost_eq (s m t b r : ℝ) :
    gapCost s m t b r = b^2 * gapCost s m t 1 r := by
  unfold gapCost
  ring

theorem gapCost_nn (ht : 0 ≤ t) (s m c r : ℝ) : 0 ≤ gapCost s m t c r := by
  unfold gapCost
  positivity

theorem expense_le (μ : Micro) (n w : ℕ) (s m v : ℝ) :
    expense μ n w s m (Real.exp (-v*w)) (Real.exp ((2*decay μ-v)*w)) ≤
      Real.exp (-v*w)*premium μ n w s m := by
  unfold expense premium
  rw [mul_add,gapCost_eq s m _ (Block.price μ n w),← mul_assoc (Real.exp ((2*decay μ-v)*w)),
    ← mul_assoc (Real.exp (-v*w)) ((factor μ n)^2)]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_right _ (gapCost_nn (mul_nonneg (by norm_num) (width_nn μ w)) _ _ _ _)
  have he : Block.price μ n w ≤ factor μ n * Real.exp (-(decay μ*w)) := price_le μ n w
  have := price_nn μ n w
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ this he 2) (Real.exp_pos _).le).trans_eq
  rw [mul_pow, sq (Real.exp _),← Real.exp_add,mul_left_comm,← Real.exp_add,mul_comm]
  congr 2
  ring

end Barrier.Multi


