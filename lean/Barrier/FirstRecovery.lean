import Barrier.RecoverCuts
/- Adapted from the LaneB recovery proofs of the square-tori formalization, DOI 10.5281/zenodo.25365332. -/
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

open SquareTrace
variable {K D E Y : Alg d} {G G' : ℝ → Alg d} {Q : Finset S}

namespace Visible
variable {A W J T V M F : Alg d} {e c u : ℝ} {B : Layout}

variable {I : Finset S}

structure FirstEstimate (A H W : Alg d) (P I : Finset S) (e u r : ℝ) : Prop where
  small : 0 ≤ e
  total : 0 ≤ u
  missing : ∀ t, Supported d Pᶜ (relativeWave A H t)
  near : ∀ t, |t| ≤ r →
    ‖twist W false (relativeWave A H t) - relativeWave A H t‖ ≤ e ∧
    ‖twist (averageOut P W) true (relativeWave A H t) - relativeWave A H t‖ ≤ e ∧
    ∃ V ∈ unitary (Alg d), ‖relativeWave A H t - V‖ ≤ e ∧ Supported d I V
  far : ∀ t, ‖twist W false (relativeWave A H t)‖ ≤ Real.exp u ∧
    ‖twist (averageOut P W) true (relativeWave A H t)‖ ≤ Real.exp u

variable {τ : Type} [Fintype τ] {root : τ → Point μ L}
variable {T' : τ → Finset S} {V' : τ → Alg d} {Z₀ : Finset S} {u₀ : ℝ}

theorem WaveCut.first (h : WaveCut B periodic loc Z₀ I U j h' K V' T' root)
    (hb : OnBand B periodic loc Z₀ u₀ W) (hw : Supported d U W) (hd : Disjoint P Z₀)
    (hu : 0 ≤ u₀) (he : 0 ≤ e) (hc : 2*r*wavePrice B μ j r V' ≤ e) (hs : e ≤ 1) :
    FirstEstimate (μ.β • energy h') K W P I e (2*u₀*absoluteMoment) r := by
  have hm := hb.average hd
  have hn := absoluteMoment_nonneg
  refine ⟨he,by positivity,fun t => disjoint_outer hd (h.support _),?_,?_⟩
  · intro t ht
    have hp := price_mono B μ j V' ht
    have h₀ := wavePrice_nonneg B μ j r V'
    have h₁ : |t| * wavePrice B μ j r V' ≤ 1/2 := by nlinarith
    have h₂ : 2*|t| * wavePrice B μ j r V' ≤ e := by nlinarith
    obtain ⟨h₃,V,hv,hx,h₄⟩ := h.charged hb hw hp h₁
    have h₅ := (h.charged hm (avg_inside P hw) hp h₁).1 true
    exact ⟨(h₃ false).trans h₂,h₅.trans h₂,V,hv,(norm_sub_rev _ _).le.trans (h₄.trans h₂),hx⟩
  intro t
  have h₀ := mul_le_of_le_one_right (Real.exp_pos (2*u₀*absoluteMoment)).le
    (unitary_bound (relative_unitary (energy_herm h' μ.β) h.herm t))
  exact ⟨(hb.global_twist (h.support t) false).trans h₀,
    (hm.global_twist (h.support t) true).trans h₀⟩

theorem WaveCut.second (h : WaveCut B periodic loc Z₀ I U j h' K V' T' root)
    (hb : OnBand B periodic loc Z₀ u₀ W) (hw : Supported d U W) (hd : Disjoint P Z₀)
    (hk : Supported d Z₀ K) (hu : 0 ≤ u₀)
    (hr : 1 ≤ r) (hc : 0 < c) (hp : wavePrice B μ j r V' ≤ c/2)
    (hl : r*c ≤ 1) (hg : 2*(2*u₀*absoluteMoment) ≤ c * Real.exp r)
    (hs : 2*diskCost*c ≤ 1) :
    let H := μ.β • energy h'
    let b := 2*(96 * Real.sqrt (diskError c))
    ‖link H W P - link K W P‖ ≤ b ∧ column P (quick H W P - quick K W P) ≤ b := by
  exact after_change (energy_herm _ _) h.herm (disjoint_outer hd (physical_energy h.localList))
    (disjoint_outer hd hk) hb.positive (h.polar_bound hb hw hu hr hc hp hl hg hs)
      (h.polar_bound (hb.average hd) (avg_inside P hw) hu hr hc hp hl hg hs)

end Visible
end Barrier.Thermal


