import Barrier.UniformBudget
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

variable {p : ℝ} {ℓ : S → ℕ}

theorem removal_bound (hd : 0 ≤ δ) (hle : δ ≤ ε) (he : ε ≤ 1/2) :
    removalCost δ ε ≤ 1+62*ε := by
  have hn := hd.trans hle
  have h₂ := mul_le_mul_of_nonneg_right he hn
  have h₃ := mul_le_mul_of_nonneg_right he (mul_nonneg hn hn)
  calc
    _ ≤ (1+6*ε)*(1+2*ε)*(1+6*ε) := by unfold removalCost; gcongr
    _ ≤ _ := by linarith

theorem Large.remove (a : Large B μ x₀) (hg : widthRatio B μ * x₀ ≤ (g:ℝ))
    (hp : 1 < p) (ht : 1/p ≤ B.duration μ) (hs : 1/p ≤ 1/2)
    (hc : Cover B periodic loc R ℓ g lines)
    (hl : Lipschitz periodic loc R ℓ) (hh : Physical μ L periodic loc h R)
    (hD : μ.D = 2) (hscale : Scale μ g) (hn : ((allCuts h ℓ g).card:ℝ) ≤ Real.exp x₀)
    (hJ : P ⊆ below R ℓ (96*g)) (hR : below R ℓ (204*g) ⊆ U)
    (he : 1+62*Real.exp (-x₀) ≤ c) :
    ∃ Λ, Removes P U p (1/p) (μ.β • energy h) c Λ := by
  obtain ⟨Λ,b⟩ := (a.budget hg hn hp ht hs).remove hc hl hh hD hscale le_rfl hJ hR
  have h₁ : Real.exp (-(4*x₀)) ≤ Real.exp (-x₀) := Real.exp_le_exp.mpr (by linarith [a.start])
  have h₂ := (removal_bound (Real.exp_pos _).le h₁ a.half).trans he
  exact ⟨Λ,b.localAction,b.range,b.fixed,fun X =>
    (b.bound X).trans (mul_le_mul_of_nonneg_right h₂ (Schatten.nonneg _ _))⟩

end Band
end Barrier.Thermal


