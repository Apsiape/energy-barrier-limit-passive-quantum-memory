import Barrier.BudgetGlobal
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

variable {p : ℝ}

theorem Large.budget (a : Large B μ x₀) (hg : widthRatio B μ * x₀ ≤ (g:ℝ))
    (hn : (n:ℝ) ≤ Real.exp x₀) (hp : 1 < p) (ht : 1/p ≤ B.duration μ)
    (hs : 1/p ≤ 1/2) :
    Budget B μ g n p (8*x₀) (Real.exp (-(4*x₀))) (Real.exp (-(4*x₀)))
      (Real.exp (-(4*x₀))) (Real.exp (-x₀)) := by
  have hx := a.start
  have hy := zero_le_one.trans hx
  obtain ⟨ha,hb⟩ := a.prices hg hn
  have hsmall : Real.exp (-(4*x₀)) ≤ 1/2 :=
    (Real.exp_le_exp.mpr (by linarith : -(4*x₀) ≤ -x₀)).trans a.half
  have hh : 2*(8*x₀)*waveCharge B μ g n (8*x₀) ≤ Real.exp (-(4*x₀)) := by
    calc
      _ ≤ 2*(8*x₀)*Real.exp (-(14*x₀)) := by gcongr
      _ ≤ Real.exp (2*x₀)*Real.exp (-(14*x₀)) :=
        mul_le_mul_of_nonneg_right a.linear (Real.exp_pos _).le
      _ ≤ _ := by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  refine ⟨hp,ht,hs,ha,hsmall,by linarith,Real.exp_pos _,a.times.1,hh,by linarith,?_,?_,
    a.times.2,a.tail hn,?_,?_,(Real.exp_pos _).le,a.half⟩
  · have hw : 0 ≤ waveCharge B μ g n (8*x₀) := by
      have := fluctuation_nonneg B μ g (8*x₀)
      have := B.nonneg
      unfold waveCharge
      positivity
    linarith [mul_le_mul_of_nonneg_right (by linarith : 2 ≤ 2*(8*x₀)) hw]
  · rw [← Real.exp_add]
    exact (a.whole_le hn).trans (Real.exp_le_exp.mpr (by linarith))
  · apply a.loss _ (small_costs hy).1 a.column
    unfold colCost polarCharge
    exact smearError_nn (by positivity) (by norm_num)
  · apply a.loss _ (small_costs hy).2 a.order
    have := momentCost_nn 0 0
    have := momentCost_nn (1/2) 0
    unfold opCost longCost polarCharge
    positivity

end Band
end Barrier.Thermal


