import Barrier.BlockSides
noncomputable section
open Matrix MeasureTheory Filter Topology NormedSpace
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
open TwoD TwoD.B
namespace Barrier.Block
open Propagation Schatten SquareTrace
set_option linter.unusedSectionVars false
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S} {h : Interaction d}
variable {P Q X F : Finset S} {A B T V : Alg d} {a : Bounds} {β u v c b r t : ℝ}
variable {φ : Alg d →L[ℂ] ℂ} {n k : ℕ}

open Thermal Thermal.Band Thermal.Visible LightCone
variable {μ : Micro} {L : ℕ} {periodic : Bool} {loc : S → Point μ L}
variable {R : Finset S} {ℓ : S → ℕ} {w m : ℕ} {i l : Fin h.count}
variable {I J : Finset (Fin h.count)}

variable {z : ℂ} {q : Circuit d}

def rotate (U M : Alg d) := U*M*Uᴴ

theorem rotate_mul (U V T : Alg d) :
    rotate (U*V) T = rotate U (rotate V T) := by
  simp only [rotate,Matrix.conjTranspose_mul,Matrix.mul_assoc]

theorem rotate_flow (hh : A.IsHermitian) (hz : z.re = 0) (T : Alg d) :
    rotate (flow A z) T = cKick A z T := by
  rw [rotate,flow_adj hh,cKick]
  have he : star z = -z := by apply Complex.ext <;> simp [hz]
  rw [show (starRingEnd ℂ) z = -z from he]

theorem gate_unitary (hh : Physical μ L periodic loc h R) (hl : Lipschitz periodic loc R ℓ)
    (hw : 2*⌊μ.r⌋₊ ≤ w) (hz : z.re = 0) :
    (circuit hh hl hw).transform z ∈ unitary (Alg d) :=
  mul_mem (flow_unitary (total_herm h μ.β _) hz)
    (mul_mem (flow_unitary (total_herm h μ.β _) (by simp [hz]))
      (flow_unitary (total_herm h μ.β _) hz))

theorem rotate_gate (hh : Physical μ L periodic loc h R) (hl : Lipschitz periodic loc R ℓ)
    (hw : 2*⌊μ.r⌋₊ ≤ w) (hz : z.re = 0) (T : Alg d) :
    let q := circuit hh hl hw
    rotate (q.transform z) T = cKick q.cut z (cKick q.thin (-z) (cKick q.band z T)) := by
  simp only [Circuit.transform,link,circuit,rotate_mul,rotate_flow (total_herm _ _ _) hz,
    rotate_flow (total_herm _ _ _) (show (-z).re = 0 by simp [hz])]

theorem rotate_in (hh : Physical μ L periodic loc h R) (hl : Lipschitz periodic loc R ℓ)
    (hw : 2*⌊μ.r⌋₊ ≤ w) (hw' : 0 < w) (hz : z.re = 0)
    (ht : Supported d (below R ℓ (30*w)) T) :
    Supported d (below R ℓ (45*w)) (rotate ((circuit hh hl hw).transform z) T) := by
  rw [rotate_gate hh hl hw hz]
  apply kick_in (cut_after hh Finset.subset_union_right)
  apply support_mono _ (below_mono R ℓ (show 30*w ≤ 45*w by omega))
  apply kick_in (band_after hh Finset.sdiff_subset (by omega))
  exact kick_in (band_after hh (Finset.Subset.refl _) (by omega)) ht _

theorem rotate_out (hh : Physical μ L periodic loc h R) (hl : Lipschitz periodic loc R ℓ)
    (hw : 2*⌊μ.r⌋₊ ≤ w) (hw' : 0 < w) (hz : z.re = 0)
    (ht : Supported d (below R ℓ (10*w))ᶜ T) :
    Supported d (below R ℓ (5*w))ᶜ (rotate ((circuit hh hl hw).transform z) T) := by
  rw [rotate_gate hh hl hw hz]
  apply kick_out (cut_after hh Finset.subset_union_left)
  apply support_mono _ (compl_le_compl (below_mono R ℓ (show 5*w ≤ 10*w by omega)))
  apply kick_out (band_after hh Finset.sdiff_subset (by omega))
  exact kick_out (band_after hh (Finset.Subset.refl _) (by omega)) ht _

end Barrier.Block


