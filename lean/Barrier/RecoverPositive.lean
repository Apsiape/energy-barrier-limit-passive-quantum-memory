import Barrier.RecoverRatio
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

def bandWeight (A W : Op ι) := boltz (1/2) A * W * boltz (1/2) A

theorem weight_factor [Nonempty ι] {A W : Op ι} (ha : A.IsHermitian) (hw : W.PosDef) :
    bandWeight A W = dressed A (half W) * (dressed A (half W))ᴴ := by
  rw [bandWeight,dressed,conjTranspose_mul,(boltz_herm ha _).eq,← mul_assoc,
    mul_assoc _ (half W),half,half_factor hw]

theorem weight_average (ha : Supported d Pᶜ A) (W : Alg d) :
    averageOut P (bandWeight A W) = bandWeight A (averageOut P W) := by
  rw [bandWeight,average_right (boltz_support ha _),average_left (boltz_support ha _),bandWeight]

theorem smooth_positive (ha : A.IsHermitian) (hh : H.IsHermitian)
    (hw : W.PosDef) (hy : Y.PosDef) (hj : J ∈ unitary (Alg d))
    (he : 0 ≤ e) (hc : ‖J-T‖ ≤ c) (hu : 0 ≤ u) (hr : fits (2*u) r)
    (hs : ∀ t : ℝ, |t| ≤ r →
      ‖twist W false (relativeWave A H t) - relativeWave A H t‖ ≤ e ∧
      ‖twist Y true (relativeWave A H t) - relativeWave A H t‖ ≤ e ∧
      ∃ V ∈ unitary (Alg d), ‖relativeWave A H t - V‖ ≤ e ∧ Commute V T)
    (hl : ∀ t : ℝ, ‖twist W false (relativeWave A H t)‖ ≤ Real.exp u ∧
      ‖twist Y true (relativeWave A H t)‖ ≤ Real.exp u) :
    let C := smoothRec A H (half W * J * (half Y)⁻¹)
    Close (loss (opCost e c r)) (C * bandWeight A Y * Cᴴ) (bandWeight A W) := by
  have : Nonempty (Config d) := config_ne d
  have hz := ratio_bound ha hh hj he hc hu hr hs hl
  dsimp only
  rw [weight_factor ha hy,weight_factor ha hw,← mul_assoc,mul_assoc _ (dressed _ _)ᴴ,
    ← conjTranspose_mul]
  exact relative_unit_close (dressed_unit ha (half_pd W).isUnit) hj hz

theorem smooth_support (ha : A.IsHermitian) (hh : H.IsHermitian) (hs : Supported d P A)
    (ht : Supported d P H) (hx : Supported d P X) : Supported d P (smoothRec A H X) := by
  refine integral_support (loop_integrable ha hh X) ?_
  intro t
  change Supported d P (lineK 0 t • dressedLoop A H X t)
  rw [dressedLoop,echoZ_real,echoZ_real]
  apply support_iff_miss.mpr
  intro x he i j
  have h₁ := boltz_support hs (1/2)
  have h₂ := support_prod (wave_support hs (-t)) (wave_support ht t)
  have h₃ := support_prod (wave_support ht (-t)) (wave_support hs t)
  exact (support_iff_miss.mp
    (support_prod (support_prod (support_prod h₁ h₂) hx)
      (support_prod h₃ (supported_inverse h₁ (boltz_pd ha _).isUnit))) x he i j).smul_left _

end Visible
end Barrier.Thermal


