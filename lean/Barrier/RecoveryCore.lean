import Barrier.RecoverySupport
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

variable {A W J : Alg d}

def shortRec (A Y W : Alg d) := zRoot (A * W) * (zRoot (A*Y))⁻¹

def coreRec (Y W : Alg d) := W * Y⁻¹

def linkRec (A Y W : Alg d) := (zPolar (A * W))ᴴ * zPolar (A*Y)

def priorRec (A Y W : Alg d) := W * linkRec A Y W * Y⁻¹

theorem zRoot_factor {Z : Op ι} (ha : IsUnit Z) : (zRoot Z)ᴴ * zRoot Z = Z * Zᴴ := by
  rw [(zRoot_pd _).isHermitian.eq,zRoot_sq ha,zGram]

theorem core_gram (hy : IsUnit Y) (hs : Supported d Pᶜ Y)
    (hp : averageOut P (Wᴴ*W) = Yᴴ*Y) : averageOut P ((coreRec Y W)ᴴ * coreRec Y W) = 1 :=
  normalize_columns _ hy hs hp

theorem link_unit (hg : IsUnit A) (hy : IsUnit Y) (hw : IsUnit W) :
    linkRec A Y W ∈ unitary (Alg d) := by
  let U : unitary (Alg d) := ⟨_,zPolar_unitary (hg.mul hw)⟩
  exact Submonoid.mul_mem _ (star U).property (zPolar_unitary (hg.mul hy))

theorem short_gram (hg : IsUnit A) (hy : IsUnit Y) (hw : IsUnit W)
    (ha : Supported d Pᶜ A) (hs : Supported d Pᶜ Y)
    (hp : averageOut P (W*Wᴴ) = Y*Yᴴ) :
    averageOut P ((shortRec A Y W)ᴴ * shortRec A Y W) = 1 := by
  apply normalize_columns _ (zRoot_pd _).isUnit (root_supported (support_prod ha hs))
  rw [zRoot_factor (hg.mul hw),zRoot_factor (hg.mul hy),
    conjTranspose_mul,conjTranspose_mul,← mul_assoc,average_right (support_adj ha),
    mul_assoc,average_left ha,hp]
  simp only [mul_assoc]

theorem short_first (hg : IsUnit A) (hy : IsUnit Y) (hw : IsUnit W) :
    shortRec A Y W = A * priorRec A Y W * A⁻¹ := by
  rw [shortRec,← zPolar_right (hg.mul hw),← zPolar_right (hg.mul hy),
    Matrix.mul_inv_rev,Matrix.mul_inv_rev,← unitary_inv (zPolar_unitary (hg.mul hy)),
    Matrix.nonsing_inv_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp
      (IsUnit.of_mul_eq_one _ (zPolar_unitary (hg.mul hy)).2)),priorRec,linkRec]
  simp only [mul_assoc]

theorem short_last (hg : IsUnit A) (hy : IsUnit Y) (hw : IsUnit W)
    (hY : Y.IsHermitian) (hW : W.IsHermitian) :
    shortRec A Y W = zPolar (A * W) * coreRec Y W * (zPolar (A*Y))ᴴ := by
  rw [shortRec,← zPolar_adj (hg.mul hw),← zPolar_adj (hg.mul hy),
    Matrix.mul_inv_rev,unitary_inv (zPolar_unitary (hg.mul hy)),
    conjTranspose_mul,conjTranspose_mul,hY.eq,hW.eq,Matrix.mul_inv_rev,coreRec]
  have he := inv_r (hg.star : IsUnit Aᴴ)
  rw [Matrix.star_eq_conjTranspose] at he
  simp only [mul_assoc]
  rw [← mul_assoc Aᴴ,he,one_mul]

end Visible
end Barrier.Thermal


