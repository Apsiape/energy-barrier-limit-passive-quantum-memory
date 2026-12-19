import Barrier.LogWidth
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

theorem Ready.remove (a : Ready B μ w z) (hp : 1 < p) (ht : 1/p ≤ B.duration μ)
    (hs : 1/p ≤ 1/2) (hc : Cover B periodic loc R ℓ (w/204) lines)
    (hl : Lipschitz periodic loc R ℓ) (hh : Physical μ L periodic loc h R)
    (hD : μ.D = 2) (hn : ((rim R ℓ (w/204) ⌊μ.r⌋₊).card:ℝ) * μ.z ≤ z)
    (hJ : P ⊆ below R ℓ (96*(w/204))) (hR : below R ℓ w ⊆ U) :
    ∃ Λ, Removes P U p (1/p) (μ.β • energy h) 32 Λ := by
  obtain ⟨x,hx,hg,hc'⟩ := a.size
  have hn' : ((allCuts h ℓ (w/204)).card:ℝ) ≤ Real.exp x := by
    apply le_trans _ (hn.trans hc')
    exact_mod_cast hc.count_terms hl hh
  apply hx.remove hg hp ht hs hc hl hh hD a.scale hn' hJ _ (by linarith [hx.half])
  intro i hi
  obtain ⟨h₁,h₂⟩ := mem_below.mp hi
  exact hR (mem_below.mpr ⟨h₁,by omega⟩)

end Band
end Barrier.Thermal


