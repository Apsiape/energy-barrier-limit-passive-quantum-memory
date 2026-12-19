import Barrier.BudgetConstants
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
open TwoD TwoD.B
namespace Barrier.Thermal
open LightCone
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

open Propagation
variable {h : Interaction d} {P U R : Finset S}
variable {b : Bounds} {r a t q j : ℝ}
variable {μ : Micro} {L : ℕ} {periodic : Bool} {loc : S → Point μ L}


open Schatten
variable {Z : ℕ → Finset S} {X : Alg d}


variable {m : ℕ} {ν : Measure ℝ} {f : ℝ → Alg d} {g : ℝ → ℝ}
variable {k : ℝ → ℂ} {H : Alg d}

variable {y v : ℝ} {h' : Interaction d}

open Planar SquareTrace
variable {τ : Type} [Fintype τ] {root : τ → Point μ L}
variable {N w M e : ℕ} {J Q : ℝ} {lines : Finset (Bool × Fin L)}
variable {T : τ → Finset S} {V : τ → Alg d}





open Visible
namespace Band
variable {B : Layout} {I D F G : Finset (Fin h.count)} {β : ℝ} {Y E : Alg d} {Z₀ : Finset S}


variable {z u c ε δ x₀ : ℝ} {g n : ℕ}

theorem Large.range (a : Large B μ x₀) (hg : widthRatio B μ * x₀ ≤ (g:ℝ)) :
    16*x₀ ≤ (g:ℝ) :=
  (mul_le_mul_of_nonneg_right (widthRatio_lb _ _) (zero_le_one.trans a.start)).trans hg

theorem Large.prices (a : Large B μ x₀) (hg : widthRatio B μ * x₀ ≤ (g:ℝ))
    (hn : (n:ℝ) ≤ Real.exp x₀) :
    price B μ n g ≤ Real.exp (-(4*x₀)) ∧
    waveCharge B μ g n (8*x₀) ≤ Real.exp (-(14*x₀)) := by
  have hx := zero_le_one.trans a.start
  have hj := B.nonneg
  have h₁ : -(B.rate μ)*(g:ℝ) ≤ -(16*x₀) := by
    linarith [a.range hg, mul_le_mul_of_nonneg_right (B.rate_ge μ) (Nat.cast_nonneg (α := ℝ) g)]
  have h₂ : -(g:ℝ) + velocity B μ * (8*x₀) ≤ -(16*x₀) := by
    unfold widthRatio at hg
    linarith
  constructor
  · unfold price
    calc
      _ ≤ Real.exp x₀ * Real.exp x₀ * Real.exp (-(16*x₀)) := by
        have := B.price_nonneg μ
        gcongr
        exact a.factor
      _ ≤ _ := by rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  have hp : 0 ≤ pulseCoeff B μ := by
    have := perRoot_nonneg B μ B.e
    unfold pulseCoeff frontCost
    positivity
  calc
    _ = pulseCoeff B μ * n * Real.exp (-(g:ℝ) + velocity B μ * (8*x₀)) := by
      rw [waveCharge, fluctuation, abs_of_nonneg (by positivity : 0 ≤ 8*x₀),
        Real.exp_add,pulseCoeff,velocity]
      ring
    _ ≤ Real.exp x₀ * Real.exp x₀ * Real.exp (-(16*x₀)) := by
      gcongr
      exact a.pulse
    _ = _ := by rw [← Real.exp_add,← Real.exp_add]; ring_nf

end Band
end Barrier.Thermal


