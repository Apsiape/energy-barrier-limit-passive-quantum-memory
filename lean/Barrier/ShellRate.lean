import Barrier.ShellPowers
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

def rate (μ : Micro) := min (decayRate μ/4) (markovRate (uniformBounds μ) μ.r)

theorem rate_pos (μ : Micro) : 0 < rate μ :=
  lt_min (by have := decayRate_pos μ; positivity)
    (markov_pos _ (zero_lt_one.trans_le μ.range_ge)).2

structure Data (μ : Micro) (w z t : ℝ) : Prop extends Range z t where
  strength : 256 ≤ z
  dim : (μ.dim:ℝ) ≤ z
  incidence : ((uniformBounds μ).I₀:ℝ) ≤ z
  coupling : (uniformBounds μ).J₀ ≤ z
  markov : markovScale (uniformBounds μ) ≤ z
  sep : sepConstant ≤ z
  factor : DoubleCut.factor ≤ z
  exp : Real.exp 2 ≤ z
  width : 0 ≤ w
  width_le : w ≤ z
  decay : Real.exp (-rate μ*w) ≤ t

theorem Data.num (a : Data μ w z t) (hx : 0 ≤ x) (hu : x ≤ 256) : Bound z t 1 0 x :=
  a.base hx (hu.trans a.strength)

theorem Data.card (a : Data μ w z t) (hn : (n:ℝ) ≤ z) : Bound z t 1 0 (n:ℝ) :=
  a.base (Nat.cast_nonneg _) hn

theorem Data.strengthJ (a : Data μ w z t) : Bound z t 1 0 (uniformBounds μ).J₀ :=
  a.base (zero_le_one.trans (uniformBounds μ).hJ) a.coupling

theorem Data.spatial (a : Data μ w z t) {r : ℝ} (hr : rate μ ≤ r) :
    Bound z t 0 1 (Real.exp (-r*w)) :=
  a.error (Real.exp_pos _).le
    ((Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hr) a.width)).trans a.decay)

theorem Data.strong (a : Data μ w z t) : Bound z t 0 1 (Real.exp (-decayRate μ*w)) :=
  a.spatial ((min_le_left _ _).trans (by linarith [decayRate_pos μ]))

theorem Data.weak (a : Data μ w z t) : Bound z t 0 1 (Real.exp (-decayRate μ*w/4)) := by
  rw [show -decayRate μ*w/4 = -(decayRate μ/4)*w by ring]
  exact a.spatial (min_le_left _ _)

theorem Data.size (a : Data μ w z t) (hn : (n:ℝ) ≤ z) :
    Bound z t 3 0 (Shell.size μ n) := by
  have h₁ := a.num (x := 1) (by norm_num) (by norm_num)
  simpa [Shell.size] using (h₁.add ((a.card hn).mul (a.card a.dim)))

theorem Data.tail (a : Data μ w z t) (hn : (n:ℝ) ≤ z) :
    Bound z t 2 1 (Shell.tail μ n w) := by
  have h₁ := a.base (markov_pos _ (zero_lt_one.trans_le μ.range_ge)).1.le a.markov
  have h₂ := a.spatial (min_le_right (decayRate μ/4) (markovRate (uniformBounds μ) μ.r))
  simpa [Shell.tail] using h₁.mul ((a.card hn).mul h₂)

end Rate

end Barrier.Shell


