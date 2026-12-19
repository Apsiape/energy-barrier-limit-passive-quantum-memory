import Barrier.ShellFraction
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

theorem Data.total (a : Data μ w z t) (hn : (n:ℝ) ≤ z)
    (hu : Bound z t 34 1 u) (hv : Real.exp (-rate μ*w) ≤ t^2)
    (hy₀ : 0 ≤ y) (hx : x ≤ liveBound μ n w u) (hy : y ≤ doubledBound μ n w u) :
    x + Real.sqrt 2 * y^(1/4:ℝ) ≤ z^46*t^(1/16:ℝ) := by
  have h₁ := a.num (x := Real.sqrt 2) (by positivity) (by
    rw [Real.sqrt_le_iff]; norm_num)
  have h₂ := (a.doubled hn hu).root (β := 1/4) (by norm_num) (by norm_num)
  have h₃ : Bound z t 46 (1/16) (liveBound μ n w u + Real.sqrt 2 *
      doubledBound μ n w u^(1/4:ℝ)) :=
    ((a.live hn hu hv).add (h₁.mul h₂)).relax (by decide) (by norm_num)
  apply le_trans _ h₃.le
  exact add_le_add hx (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hy₀ hy (by norm_num)) (by positivity))

def common (μ : Micro) (w x : ℝ) := max (Real.exp (-(rate μ/2)*w)) x

theorem common_sq (μ : Micro) (w x : ℝ) :
    Real.exp (-rate μ*w) ≤ common μ w x ^ 2 := by
  apply le_trans _ (pow_le_pow_left₀ (Real.exp_pos _).le (le_max_left _ _) 2)
  rw [sq,← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

theorem common_small (μ : Micro) (hw : 0 ≤ w) (hx : x ≤ 1) : common μ w x ≤ 1 :=
  max_le (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (half_pos (rate_pos μ)).le) hw)) hx

theorem common_split (μ : Micro) (w : ℝ) (hx : 0 ≤ x) :
    common μ w x ^ (1/16:ℝ) ≤ Real.exp (-(rate μ/32)*w) + x^(1/16:ℝ) := by
  unfold common
  rcases max_choice (Real.exp (-(rate μ/2)*w)) x with he|he
  · rw [he,← Real.exp_mul,show -(rate μ/2)*w*(1/16) = -(rate μ/32)*w by ring]
    exact le_add_of_nonneg_right (Real.rpow_nonneg hx _)
  · rw [he]
    exact le_add_of_nonneg_left (Real.exp_pos _).le

end Rate

end Barrier.Shell


