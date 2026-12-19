import Barrier.LevelRemoval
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

def pole := 2*(96*Real.sqrt (Real.exp 1 * (2*diskCost)))

theorem pole_nonneg : 0 ≤ pole := by unfold pole; positivity

theorem charge_eq (x : ℝ) :
    polarCharge (Real.exp (-(4*x))) = pole * Real.exp (-(2*x)) := by
  have hd := diskCost_pos
  rw [polarCharge,diskError,← mul_assoc (Real.exp 1),Real.sqrt_mul (by positivity),pole,
    show Real.exp (-(4*x)) = Real.exp (-(2*x))^2 from
      by rw [sq,← Real.exp_add]; ring_nf,
    Real.sqrt_sq (Real.exp_pos _).le]
  ring

def columnCoeff := (2+2*pole)*momentCost (1/2) 0 + 2*momentCost (1/2) 1
def orderCoeff := (5+2*pole)*momentCost 0 0 + 2*momentCost (1/2) 0

theorem columnCoeff_nn : 0 ≤ columnCoeff := by
  unfold columnCoeff
  have := pole_nonneg
  have := momentCost_nn (1/2) 0
  have := momentCost_nn (1/2) 1
  positivity

theorem orderCoeff_nn : 0 ≤ orderCoeff := by
  unfold orderCoeff
  have := pole_nonneg
  have := momentCost_nn 0 0
  have := momentCost_nn (1/2) 0
  positivity

theorem small_costs (hx : 0 ≤ x₀) :
    let c := Real.exp (-(4*x₀))
    let r := 8*x₀
    colCost c (polarCharge c) r ≤ columnCoeff * Real.exp (-(2*x₀)) ∧
    opCost c (polarCharge c) r ≤ orderCoeff * Real.exp (-(2*x₀)) := by
  dsimp only
  rw [charge_eq]
  let y := Real.exp (-(2*x₀))
  have h₁ : Real.exp (-(4*x₀)) ≤ y := Real.exp_le_exp.mpr (by linarith)
  have h₂ : Real.exp (-(8*x₀)) ≤ y := Real.exp_le_exp.mpr (by linarith)
  have h₃ : Real.exp (-(4*x₀)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h₄ := mul_le_of_le_one_right (Real.exp_pos (-(4*x₀))).le h₃
  have hm := momentCost_nn (1/2) 0
  have hn := momentCost_nn (1/2) 1
  have ht := momentCost_nn 0 0
  constructor
  · rw [colCost,smearError,neg_one_mul,zero_add,columnCoeff]
    change _ ≤ _ * y
    calc
      _ ≤ (2*y+2*(pole*y))*momentCost (1/2) 0 + 2*y*momentCost (1/2) 1 := by gcongr
      _ = _ := by ring
  rw [opCost,longCost,orderCoeff]
  change _ ≤ _ * y
  have he : Real.exp (-(4*x₀))*(1+Real.exp (-(4*x₀))) + Real.exp (-(4*x₀)) +
      2*Real.exp (-(4*x₀)) + 2*(pole*y) ≤ (5+2*pole)*y := by linarith
  calc
    _ ≤ (5+2*pole)*y*momentCost 0 0 + 2*y*momentCost (1/2) 0 := by gcongr
    _ = _ := by ring

end Band
end Barrier.Thermal


