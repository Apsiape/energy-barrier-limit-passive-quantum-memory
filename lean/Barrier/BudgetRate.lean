import Barrier.SmoothFinal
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

open Thermal Thermal.Visible
open scoped ComplexConjugate
variable {I : Type} [Fintype I] {P Q R : Finset S} {z : ℂ}
variable {J K : I → Alg d} {W G L M N : Alg d}

open Example
variable {A₁ A₂ F D₁ : Alg d}

open Thermal.Band Schedule
variable {μ : Micro} {n w : ℕ} {loc : S → Point μ n} {periodic : Bool}
variable {ℓ : S → ℕ} {h : Interaction d}

namespace Estimates
open Shell.Rate
variable {Z T₁ x y : ℝ} {j k : ℕ}


def speed (μ : Micro) := min (decay μ) (min (16*μ.r⁻¹) (windowSize μ)) / 4

theorem speed_pos (μ : Micro) : 0 < speed μ := by
  have := decay_pos μ
  have := window_pos μ
  have := zero_lt_one.trans_le μ.range_ge
  unfold speed
  positivity

def tiny (μ : Micro) (w : ℕ) := Real.exp (-(speed μ*w)/2)

theorem tiny_le (μ : Micro) (w : ℕ) : tiny μ w ≤ 1 :=
  Real.exp_le_one_iff.mpr (by
    have := speed_pos μ
    have : 0 ≤ speed μ*w := by positivity
    linarith)

theorem tiny_sq (μ : Micro) (w : ℕ) :
    tiny μ w ^ 2 = Real.exp (-(speed μ*w)) := by
  rw [tiny,sq,← Real.exp_add]
  congr 1
  ring

theorem speed_bounds (μ : Micro) :
    speed μ ≤ decay μ ∧ speed μ ≤ 16*μ.r⁻¹ ∧ speed μ ≤ windowSize μ := by
  have he := speed_pos μ
  have h₁ := min_le_left (decay μ) (min (16*μ.r⁻¹) (windowSize μ))
  have h₂ := min_le_right (decay μ) (min (16*μ.r⁻¹) (windowSize μ))
  unfold speed at *
  exact ⟨by linarith,by linarith [min_le_left (16*μ.r⁻¹) (windowSize μ)],
    by linarith [min_le_right (16*μ.r⁻¹) (windowSize μ)]⟩

theorem tiny_bound (hw : x ≥ speed μ) (w : ℕ) :
    Real.exp (-(x*w)) ≤ tiny μ w ^ 2 := by
  rw [tiny_sq,Real.exp_le_exp,neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg _)

end Estimates

end Barrier.Multi


