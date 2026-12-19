import Barrier.RecoverPositive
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

theorem half_support (hx : Supported d P X) : Supported d P (half X) := by
  have hg := exterior_log hx
  apply flow_support
  simpa using! supported_scale hg (-1)

set_option maxHeartbeats 600000 in
theorem half_product (ha : A.PosDef) (hw : W.PosDef) (hs : Supported d P A)
    (ht : Supported d Q W) (hd : Disjoint P Q) :
    half (A*W) = half A * half W := by
  have : Nonempty (Config d) := config_ne d
  have hc := support_comm (half_support hs) (half_support ht) hd
  have hp : (A*W).PosDef :=
    (show IsStrictlyPositive (A*W) from ⟨(support_comm hs ht hd).mul_nonneg
      ha.posSemidef.nonneg hw.posSemidef.nonneg,ha.isUnit.mul hw.isUnit⟩).posDef
  apply positive_square_unique (half_pd (A*W)).posSemidef.nonneg
    (hc.mul_nonneg (half_pd A).posSemidef.nonneg (half_pd W).posSemidef.nonneg)
  rw [half_sq hp,mul_assoc,← mul_assoc (half W),← hc.eq,mul_assoc (half A) (half W),
    half_sq hw,← mul_assoc,half_sq ha]

theorem separate_prior (ha : A.PosDef) (hw : W.PosDef) (hy : Y.PosDef)
    (hs : Supported d P A) (ht : Supported d Q W) (ht' : Supported d Q Y)
    (hj : Supported d Q J) (hd : Disjoint P Q) :
    half (A*W) * J * (half (A*Y))⁻¹ = half W * J * (half Y)⁻¹ := by
  have : Nonempty (Config d) := config_ne d
  have hc := support_comm (half_support hs)
    (support_prod (support_prod (half_support ht) hj)
      (supported_inverse (half_support ht') (half_pd Y).isUnit)) hd
  rw [half_product ha hw hs ht hd,half_product ha hy hs ht' hd,Matrix.mul_inv_rev,
    mul_assoc (half A),← mul_assoc,mul_assoc (half A),hc.eq,
    mul_assoc _ (half A),inv_r (half_pd A).isUnit,mul_one]

theorem half_gram (hw : W.PosDef) (P : Finset S) :
    averageOut P (half W * (half W)ᴴ) = half (averageOut P W) * (half (averageOut P W))ᴴ := by
  have : Nonempty (Config d) := config_ne d
  rw [half,half,half_factor hw,half_factor (avg_positive P hw)]

end Visible
end Barrier.Thermal


