import Barrier.LevelSeparation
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

variable {ℓ : S → ℕ} {g a₀ a₁ a₂ : ℕ} {x y : S} {i : Fin h.count}

variable {W : Alg d} {r₀ u₀ c₀ e₀ : ℝ}

theorem exit_away : Disjoint (exitZone R ℓ g) (belt R ℓ g) :=
  (belt_disjoint.mono_right Finset.subset_union_right).symm

theorem first_estimate (a : Cover B periodic loc R ℓ g lines)
    (hl : Lipschitz periodic loc R ℓ) (hh : Physical μ L periodic loc h R)
    (hg : Scale μ g) (hb : OnBand B periodic loc (belt R ℓ g) u₀ W)
    (hw : Supported d (outerEnd R ℓ g ∪ innerEnd R ℓ g) W)
    (hu : 0 ≤ u₀) (he : 0 ≤ e₀)
    (hc : 2*r₀*wavePrice B μ g r₀ (terms h μ.β (crossing h ℓ (168*g))) ≤ e₀)
    (hs : e₀ ≤ 1) :
    FirstEstimate (total h μ.β (middle h R ℓ g)) (total h μ.β (firstList h R ℓ g))
      W (exitZone R ℓ g) (firstZone R ℓ g) e₀ (2*u₀*absoluteMoment) r₀ := by
  obtain ⟨k,hk,hx⟩ := wave_cut hh (Finset.filter_subset _ _) middle_in
    (cuts_order hl hh hg).1 (cut_front a hl hh (by simp [levels])) (first_clear hl hh hg)
  rw [← hk]
  exact hx.first hb hw exit_away hu he hc hs

theorem second_estimate (a : Cover B periodic loc R ℓ g lines)
    (hl : Lipschitz periodic loc R ℓ) (hh : Physical μ L periodic loc h R)
    (hg : Scale μ g) (hb : OnBand B periodic loc (belt R ℓ g) u₀ W)
    (hw : Supported d (innerEnd R ℓ g) W) (hu : 0 ≤ u₀)
    (hr : 1 ≤ r₀) (hc : 0 < c₀)
    (hp : wavePrice B μ g r₀ (terms h μ.β (crossing h ℓ (132*g))) ≤ c₀/2)
    (ht : r₀*c₀ ≤ 1) (hv : 2*(2*u₀*absoluteMoment) ≤ c₀ * Real.exp r₀)
    (hs : 2*diskCost*c₀ ≤ 1) :
    let H := total h μ.β (firstList h R ℓ g)
    let K := total h μ.β (secondList h R ℓ g)
    let b := 2*(96 * Real.sqrt (diskError c₀))
    let P := exitZone R ℓ g
    ‖link H W P - link K W P‖ ≤ b ∧ column P (quick H W P - quick K W P) ≤ b := by
  obtain ⟨k,hk,hx⟩ := wave_cut hh (Finset.filter_subset _ _) first_in
    (cuts_order hl hh hg).2 (cut_front a hl hh (by simp [levels])) (second_clear hl hh hg)
  rw [← hk]
  exact hx.second hb hw exit_away (second_in.support _) hu hr hc hp ht hv hs

end Band
end Barrier.Thermal


