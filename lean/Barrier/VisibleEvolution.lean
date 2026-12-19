import Barrier.WaveCut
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




variable {A₀ B₀ G₀ : ℝ → Alg d} {C D : ℝ}

variable {K K' : Alg d}

variable {z z' : Point μ L} {Y : Alg d} {u s : ℝ}

variable {A₁ B₁ G₁ : ℝ → Alg d} {C₁ D₁ q₁ q₂ p E F : ℝ}

variable {n : ℕ}

variable {g₀ : Interaction d} {H' : Alg d}

namespace Visible
variable {B : Layout} {M₀ : Alg d} {Z₀ : Finset S} {c u₀ : ℝ}

variable {G G' A A' : ℝ → Op ι} {pos : Bool} {I : Finset S}

/-- The relative evolution of the two band Hamiltonians is insensitive
to the end weight and admits a unitary supported near the changed cut. -/
theorem WaveCut.evolution (hc : WaveCut B periodic loc Z₀ I U j h K' V T root)
    (hb : OnBand B periodic loc Z₀ u₀ H) (hh : Supported d U H)
    (ht : |t| * wavePrice B μ j t V ≤ 1/2) :
    let Q := relativeWave (μ.β • energy h) K' t
    let ε := 2*(|t| * wavePrice B μ j t V)
    (∀ positive : Bool, ‖twist H positive Q - Q‖ ≤ ε) ∧
    (∃ W ∈ unitary (Alg d), Supported d I W ∧ ‖W-Q‖ ≤ ε) := by
  have : Nonempty (Config d) := config_ne d
  have hn := wavePrice_nonneg B μ j t V
  exact ⟨fun p => twist_wave (energy_herm _ _) hc.herm H p hn ht fun _ hu =>
      hc.conjugated hb hh p hu,
    local_wave (energy_herm _ _) hc.herm hn ht fun _ hu => hc.truncated hu⟩

theorem WaveCut.charged (hc : WaveCut B periodic loc Z₀ I U j h K' V T root)
    (hb : OnBand B periodic loc Z₀ u₀ H) (hh : Supported d U H)
    (hs : wavePrice B μ j t V ≤ C)
    (ht : |t| * C ≤ 1/2) :
    let Q := relativeWave (μ.β • energy h) K' t
    (∀ positive : Bool, ‖twist H positive Q - Q‖ ≤ 2*|t| *C) ∧
    (∃ W ∈ unitary (Alg d), Supported d I W ∧ ‖W-Q‖ ≤ 2*|t| *C) := by
  have hu := mul_le_mul_of_nonneg_left hs (abs_nonneg t)
  have he := (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 2)).trans_eq
    (mul_assoc _ _ _).symm
  obtain ⟨h₁,W,hw,hx,h₂⟩ := hc.evolution hb hh (hu.trans ht)
  exact ⟨fun pos => (h₁ pos).trans he,W,hw,hx,h₂.trans he⟩

end Visible
end Barrier.Thermal

