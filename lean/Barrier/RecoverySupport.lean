import Barrier.AverageColumn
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

theorem inv_l {A : Op ι} (ha : IsUnit A) : A⁻¹*A = 1 :=
  Matrix.nonsing_inv_mul _ (A.isUnit_iff_isUnit_det.mp ha)

theorem inv_r {A : Op ι} (ha : IsUnit A) : A*A⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (A.isUnit_iff_isUnit_det.mp ha)

theorem unitary_inv {U : Op ι} (hu : U ∈ unitary (Op ι)) : U⁻¹ = Uᴴ :=
  Matrix.inv_eq_left_inv hu.1


theorem supported_inverse (hs : Supported d P X) (hx : IsUnit X) :
    Supported d P X⁻¹ := by
  apply support_iff_miss.mpr
  intro x he i j
  apply hx.mul_right_cancel
  rw [mul_assoc,(support_iff_miss.mp hs x he i j).symm.eq,← mul_assoc,
    inv_l hx,one_mul,mul_assoc,inv_l hx,mul_one]

theorem root_supported (hs : Supported d P X) : Supported d P (zRoot X) := by
  have hh := exterior_log (support_prod hs (support_adj hs))
  have ha : Supported d P (zLog X) := by
    apply support_iff_miss.mpr
    intro x hx i j
    simpa only [neg_neg,zLog,zGram] using (support_iff_miss.mp hh x hx i j).neg_left
  exact flow_support ha _

theorem polar_supported (hs : Supported d P X) : Supported d P (zPolar X) :=
  support_prod (supported_inverse (root_supported hs) (zRoot_pd _).isUnit) hs

theorem normalize_columns (X : Alg d) (hr : IsUnit Y) (hs : Supported d Pᶜ Y)
    (he : averageOut P (Xᴴ*X) = Yᴴ*Y) :
    averageOut P ((X * Y⁻¹)ᴴ * (X * Y⁻¹)) = 1 := by
  have ht := supported_inverse hs hr
  rw [conjTranspose_mul,mul_assoc,← mul_assoc Xᴴ,average_left (support_adj ht),
    average_right ht,he,mul_assoc Yᴴ,inv_r hr,mul_one,← conjTranspose_mul,inv_r hr,conjTranspose_one]

end Visible
end Barrier.Thermal


