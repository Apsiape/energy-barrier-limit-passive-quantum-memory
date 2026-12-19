import Barrier.BudgetPrices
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

theorem Large.linear (a : Large B μ x₀) : 2*(8*x₀) ≤ Real.exp (2*x₀) := by
  rw [two_mul x₀, Real.exp_add]
  have ht : x₀ ≤ Real.exp x₀ := by linarith [Real.add_one_le_exp x₀]
  rw [show 2*(8*x₀) = 16*x₀ by ring]
  exact mul_le_mul a.exp ht (by linarith [a.start]) (Real.exp_pos _).le

theorem Large.whole_le (a : Large B μ x₀) (hn : (n:ℝ) ≤ Real.exp x₀) :
    2*globalCharge B n ≤ Real.exp (2*x₀) := by
  have := B.nonneg
  have := absoluteMoment_nonneg
  rw [two_mul x₀, Real.exp_add, globalCharge]
  calc
    _ = 2*(2*B.J*absoluteMoment)*n := by ring
    _ ≤ _ := by gcongr; exact a.whole

theorem Large.tail (a : Large B μ x₀) (hn : (n:ℝ) ≤ Real.exp x₀) :
    fits (2*globalCharge B n) (8*x₀) := by
  have hz := gapCoeff_pos
  have hgap : 1 ≤ gapCoeff * Real.exp x₀ := by
    simpa [hz.ne'] using mul_le_mul_of_nonneg_left a.gap hz.le
  unfold fits
  calc
    _ ≤ 4 * Real.exp (2*x₀) := by linarith [a.whole_le hn, a.linear, a.start]
    _ ≤ Real.exp x₀ * Real.exp (2*x₀) := by gcongr; linarith [a.exp]
    _ ≤ gapCoeff * Real.exp x₀ * (Real.exp x₀ * Real.exp (2*x₀)) :=
      le_mul_of_one_le_left (by positivity) hgap
    _ ≤ gapCoeff * Real.exp (8*x₀) := by
      rw [mul_assoc, ← Real.exp_add, ← Real.exp_add]
      gcongr
      linarith [a.start]

theorem Large.times (a : Large B μ x₀) :
    (8*x₀)*Real.exp (-(4*x₀)) ≤ 1 ∧ 2*diskCost*Real.exp (-(4*x₀)) ≤ 1 := by
  have hx := a.start
  have hz : Real.exp (2*x₀)*Real.exp (-(4*x₀)) ≤ 1 := by
    rw [← Real.exp_add,Real.exp_le_one_iff]; linarith
  have hd : 2*diskCost ≤ Real.exp (2*x₀) :=
    a.disk.trans (Real.exp_le_exp.mpr (by linarith))
  exact ⟨(mul_le_mul_of_nonneg_right (by linarith [a.linear] : 8*x₀ ≤ Real.exp (2*x₀))
    (Real.exp_pos _).le).trans hz,(mul_le_mul_of_nonneg_right hd (Real.exp_pos _).le).trans hz⟩

end Band
end Barrier.Thermal


