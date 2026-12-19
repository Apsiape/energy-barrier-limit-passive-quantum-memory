import Barrier.ShellRate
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

variable {I U : Finset S}

theorem Data.region (a : Data μ w z t) (hu : (U.card:ℝ) ≤ z) :
    Bound z t 4 0 (regionSize (uniformBounds μ) U) := by
  have h := a.card hu
  have hd : Bound z t 1 0 ((uniformBounds μ).d₀:ℝ) := a.card a.dim
  simpa [regionSize] using (((h.mul (a.card a.incidence)).mul a.strengthJ).add (h.mul hd))

theorem Data.radius (a : Data μ w z t) (hu : (U.card:ℝ) ≤ z) :
    Bound z t 7 0 (w+8*regionSize (uniformBounds μ) U+1) := by
  have h₁ := a.num (x := 1) (by norm_num) (by norm_num)
  have h₈ := a.num (x := 8) (by norm_num) (by norm_num)
  simpa using ((a.base a.width a.width_le).add (h₈.mul (a.region hu))).add h₁

theorem Data.evolution (a : Data μ w z t) (hr : Bound z t 7 0 x) :
    Bound z t 17 0 (evolutionCost 1 x) := by
  have h₁ := a.num (x := 1) (by norm_num) (by norm_num)
  have h₆ := a.num (x := 6) (by norm_num) (by norm_num)
  have h₁₂ := a.num (x := 12) (by norm_num) (by norm_num)
  have h₁₆ := a.num (x := 16) (by norm_num) (by norm_num)
  have h₃₂ := a.num (x := 32) (by norm_num) (by norm_num)
  have h₆₄ := a.num (x := 64) (by norm_num) (by norm_num)
  have he := a.base (Real.exp_pos _).le a.exp
  have he' := a.base (Real.exp_pos 1).le ((Real.exp_le_exp.mpr (by norm_num : (1:ℝ) ≤ 2)).trans a.exp)
  have h := (h₁₆.mul ((h₁.add (h₆.mul hr)).mul he')).add h₁₂
  have h' := (h₁₆.mul (h₃₂.add h₁)).mul he
  simpa [evolutionCost] using h₆₄.add (h.mul h')

theorem Data.average (a : Data μ w z t) (hi : (I.card:ℝ) ≤ z) (hu : (U.card:ℝ) ≤ z) :
    Bound z t 20 1 (avgCost μ I U w 1) := by
  have h := (a.card hi).mul (a.card a.dim).sq
  simpa [avgCost] using h.mul ((a.evolution (a.radius hu)).mul a.weak)

theorem Data.potential (a : Data μ w z t) (hi : (I.card:ℝ) ≤ z) (hu : (U.card:ℝ) ≤ z)
    (hm : (m:ℝ) ≤ z) : Bound z t 32 1 (potentialCost μ I U w 1 m) := by
  have h₁ := a.num (x := 1) (by norm_num) (by norm_num)
  have h₂ := a.num (x := 2) (by norm_num) (by norm_num)
  have h₁₀ := a.num (x := 10) (by norm_num) (by norm_num)
  have h := h₂.mul (((a.card hm).mul (h₁.add (h₁₀.mul (a.radius hu)))).add h₂)
  simpa [potentialCost] using h.mul (a.average hi hu)

theorem Data.scale (a : Data μ w z t) (hp : (P.card:ℝ) ≤ z) :
    Bound z t 5 0 (errorScale μ P) := by
  have h₁ := a.num (x := 1) (by norm_num) (by norm_num)
  have h₂ := a.num (x := 256) (by norm_num) (by norm_num)
  simpa [errorScale] using h₂.mul (h₁.add (((a.card hp).mul (a.card a.incidence)).mul a.strengthJ))

end Rate

end Barrier.Shell


