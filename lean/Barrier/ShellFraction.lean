import Barrier.ShellError
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
open TwoD TwoD.B
namespace Barrier.Shell
open Schatten Propagation SquareTrace
set_option linter.unusedSectionVars false
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S} {h : Interaction d}
variable {μ : Micro} {L : ℕ} {periodic : Bool} {loc : S → Point μ L}
variable {R P X Y Q F : Finset S} {w u v : ℝ} {i j m : ℕ} {ρ σ : Alg d}

namespace Rate
variable {z t α β x y : ℝ} {n l k : ℕ}

theorem Data.noise (a : Data μ w z t) (hn : (n:ℝ) ≤ z)
    (hu : Bound z t 34 1 u) :
    Bound z t 39 (3/4) (Shell.noise μ n w u) := by
  have h₁ := a.num (x := 12) (by norm_num) (by norm_num)
  have h₂ := hu.root (β := 3/4) (by norm_num) (by norm_num)
  have h₃ := (a.tail hn).add ((h₁.mul (a.size hn)).mul h₂)
  exact h₃.relax (by decide) (by norm_num)

theorem Data.doubled (a : Data μ w z t) (hn : (n:ℝ) ≤ z)
    (hu : Bound z t 34 1 u) :
    Bound z t 44 (1/4) (doubledBound μ n w u) := by
  have h₁ := a.num (x := 3) (by norm_num) (by norm_num)
  have h₂ := (a.noise hn hu).root (β := 3/8) (by norm_num) (by norm_num)
  have h₃ := a.base DoubleCut.factor_pos.le a.factor
  exact (h₁.mul ((h₃.mul (a.size hn)).mul h₂)).relax (by decide) (by norm_num)

theorem Data.tail_square (a : Data μ w z t) (hn : (n:ℝ) ≤ z)
    (hv : Real.exp (-rate μ*w) ≤ t^2) :
    Bound z t 2 2 (Shell.tail μ n w) := by
  have h₁ := a.base (markov_pos _ (zero_lt_one.trans_le μ.range_ge)).1.le a.markov
  have h₂ : Bound z t 0 2 (Real.exp (-markovRate (uniformBounds μ) μ.r*w)) := by
    refine ⟨a.toRange,(Real.exp_pos _).le,?_⟩
    rw [pow_zero,one_mul, Real.rpow_two]
    exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (neg_le_neg (min_le_right _ _)) a.width)).trans hv
  simpa [Shell.tail] using h₁.mul ((a.card hn).mul h₂)

theorem Data.live (a : Data μ w z t) (hn : (n:ℝ) ≤ z)
    (hu : Bound z t 34 1 u) (hv : Real.exp (-rate μ*w) ≤ t^2) :
    Bound z t 36 (1/16) (liveBound μ n w u) := by
  have h₁ := a.num (x := 4) (by norm_num) (by norm_num)
  have h₂ := a.base sepConstant_pos.le a.sep
  have h₃ := (a.tail_square hn hv).root (β := 1/32) (by norm_num) (by norm_num)
  have h₄ := (h₁.mul ((h₂.mul (a.size hn).sq).mul h₃)).add (h₁.mul hu)
  exact h₄.relax (by decide) (by norm_num)

end Rate

end Barrier.Shell


