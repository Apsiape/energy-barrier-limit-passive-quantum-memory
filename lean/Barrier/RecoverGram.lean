import Barrier.RecoverOrbit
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
variable {α : Type} [Fintype α] {B : Layout}

variable {A W J T V : Alg d} {e c : ℝ}

def colCost (e c r : ℝ) := smearError (1/2) (2*e+2*c) 2 0 1 r

def loss (a : ℝ) := (2+a)*a

theorem smooth_gram (ha : A.IsHermitian) (hb : H.IsHermitian) (hy : IsUnit Y) (hw : IsUnit W)
    (hH : Supported d Pᶜ H) (hY : Supported d Pᶜ Y)
    (hp : averageOut P (W*Wᴴ) = Y*Yᴴ)
    (he : 0 ≤ e) (hb' : column P (shortRec (boltz (1/2) H) Y W - T) ≤ c)
    (hQ : ∀ t, Supported d Pᶜ (relativeWave A H t))
    (hs : ∀ t : ℝ, |t| ≤ r → ∃ U ∈ unitary (Alg d), Supported d Pᶜ U ∧
      ‖relativeWave A H t - U‖ ≤ e ∧ Commute U T) :
    let C := smoothRec A H (priorRec (boltz (1/2) H) Y W)
    Close (loss (colCost e c r)) (averageOut P (Cᴴ*C)) 1 := by
  have h1 := short_gram (boltz_pd hb (1/2)).isUnit hy hw (boltz_support hH _) hY hp
  have h2 := orbit_column ha hb (column_one _ h1) he hb' zero_le_one hQ hs
  rw [← smooth_recovery ha hb hy hw] at h2
  exact close_gram h1 h2

end Visible
end Barrier.Thermal


