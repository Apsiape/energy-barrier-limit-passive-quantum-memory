import Barrier.PolarAdjoint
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

open scoped ComplexConjugate

theorem price_mono (B : Layout) (μ : Micro) (j : ℝ) (V : τ → Alg d)
    (ht : |t| ≤ r) : wavePrice B μ j t V ≤ wavePrice B μ j r V := by
  unfold wavePrice fluctuation
  have hn := perRoot_nonneg B μ B.e
  have hs := speed_nonneg (uniformBounds μ) (B.lossF μ+1+1) μ.r
  have hc := front_nonneg (uniformBounds μ) (Finset.univ : Finset (Fin (uniformBounds μ).m₀))
    (B.lossF μ + 1)
  have hh := ht.trans (le_abs_self r)
  gcongr

theorem WaveCut.short_norm (h : WaveCut B periodic loc Z₀ I U j g₀ K' V T root)
    (hb : OnBand B periodic loc Z₀ u₀ H) (hh : Supported d U H)
    (hc : 0 ≤ c) (hu : wavePrice B μ j r V ≤ c/2)
    (hl : r*c ≤ 1) (pos : Bool) (ht : |t| ≤ r) :
    ‖twist H pos (relativeWave (μ.β • energy g₀) K' t)‖ ≤ Real.exp (c*|t|) := by
  have h₀ := (price_mono B μ j V ht).trans hu
  have h₁ : |t| * (c/2) ≤ 1/2 := by nlinarith
  have he := (h.charged hb hh h₀ h₁).1 pos
  have hj := unitary_bound (relative_unitary (energy_herm g₀ μ.β) h.herm t)
  apply (norm_le_norm_sub_add _ (relativeWave (μ.β • energy g₀) K' t)).trans
  exact (add_le_add he hj).trans ((by ring : 2*|t| *(c/2)+1 = c*|t|+1).le.trans
    (Real.add_one_le_exp _))

theorem WaveCut.long_norm (h : WaveCut B periodic loc Z₀ I U j g₀ K' V T root)
    (hb : OnBand B periodic loc Z₀ u₀ H) (hu : 0 ≤ u₀) (pos : Bool) (t : ℝ) :
    ‖twist H pos (relativeWave (μ.β • energy g₀) K' t)‖ ≤
      Real.exp ((2*u₀*absoluteMoment)*(1+|t|)) := by
  apply (hb.global_twist (h.support t) pos).trans
  apply (mul_le_of_le_one_right (Real.exp_pos _).le
    (unitary_bound (relative_unitary (energy_herm _ _) h.herm t))).trans
  rw [Real.exp_le_exp]
  have := absoluteMoment_nonneg
  exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (abs_nonneg _))

theorem WaveCut.echo_bounds (h : WaveCut B periodic loc Z₀ I U j g₀ K' V T root)
    (hb : OnBand B periodic loc Z₀ u₀ H) (hh : Supported d U H) (h₀ : 0 ≤ u₀)
    (hr : 1 ≤ r) (hc : 0 ≤ c) (hu : wavePrice B μ j r V ≤ c/2)
    (hl : r*c ≤ 1) (hg : 2*(2*u₀*absoluteMoment) ≤ c * Real.exp r) :
    EchoBound (μ.β • energy g₀) K' (half H) c ∧ EchoBound K' (μ.β • energy g₀) (half H) c := by
  have : Nonempty (Config d) := config_ne d
  have hn := absoluteMoment_nonneg
  constructor
  · apply echo_majorize hr hc (by positivity) hg
    · intro t ht
      rw [half_twist]
      exact h.short_norm hb hh hc hu hl true ht
    intro t _
    rw [half_twist]
    exact h.long_norm hb h₀ true t
  apply echo_majorize hr hc (by positivity) hg
  · intro t ht
    rw [reversed_norm (energy_herm _ _) h.herm]
    exact h.short_norm hb hh hc hu hl false ht
  intro t _
  rw [reversed_norm (energy_herm _ _) h.herm]
  exact h.long_norm hb h₀ false t

theorem WaveCut.polar_bound (h : WaveCut B periodic loc Z₀ I U j g₀ K' V T root)
    (hb : OnBand B periodic loc Z₀ u₀ H) (hh : Supported d U H) (h₀ : 0 ≤ u₀)
    (hr : 1 ≤ r) (hc : 0 < c) (hu : wavePrice B μ j r V ≤ c/2)
    (hl : r*c ≤ 1) (hg : 2*(2*u₀*absoluteMoment) ≤ c * Real.exp r)
    (hs : 2*diskCost*c ≤ 1) :
    ‖zPolar (dressed (μ.β • energy g₀) (half H)) - zPolar (dressed K' (half H))‖ ≤
      96 * Real.sqrt (diskError c) := by
  have : Nonempty (Config d) := config_ne d
  obtain ⟨ha,hb'⟩ := h.echo_bounds hb hh h₀ hr hc.le hu hl hg
  exact polar_compare (energy_herm _ _) h.herm (half_pd H).isUnit (half_pd H).isHermitian
    hc hs ha hb'

end Visible
end Barrier.Thermal

