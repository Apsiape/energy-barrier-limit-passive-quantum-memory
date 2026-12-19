import Barrier.OrbitColumns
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

variable {A W J T V : Alg d}

theorem positive_square_unique {A B : Op ι} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (he : A*A = B*B) : A = B := by
  calc
    A = CFC.sqrt (A*A) := (CFC.sqrt_mul_self A ha).symm
    _ = B := by rw [he,CFC.sqrt_mul_self B hb]

theorem polar_split (ha : A.PosDef) (hx : IsUnit X)
    (hs : Supported d P A) (ht : Supported d Q X) (hd : Disjoint P Q) :
    zPolar (A * X) = zPolar X := by
  have hc := support_comm hs (root_supported ht) hd
  have hh : 0 ≤ A * zRoot X := hc.mul_nonneg ha.posSemidef.nonneg (zRoot_pd X).posSemidef.nonneg
  have he : zRoot (A * X) = A * zRoot X := by
    apply positive_square_unique (zRoot_pd _).posSemidef.nonneg hh
    rw [zRoot_sq (ha.isUnit.mul hx),zGram,conjTranspose_mul,ha.isHermitian.eq,
      ← mul_assoc, mul_assoc A X,← zGram,← zRoot_sq hx]
    simp only [mul_assoc]
    rw [hc.eq]
  apply (zRoot_pd (A*X)).isUnit.mul_left_cancel
  rw [zRoot_left,he,mul_assoc,zRoot_left]

theorem polar_far (ha : A.PosDef) (hx : IsUnit X) (hw : IsUnit W)
    (hs : Supported d P A) (ht : Supported d Q X) (hu : Supported d Q W)
    (hd : Disjoint P Q) : Supported d Q (zPolar (A * X * W)) := by
  rw [mul_assoc,polar_split ha (hx.mul hw) hs (support_prod ht hu) hd]
  exact polar_supported (support_prod ht hu)

theorem rec_far (ha : A.PosDef) (hx : IsUnit X) (hy : Y.PosDef) (hw : W.PosDef)
    (hs : Supported d P A) (ht : Supported d Q X) (hu : Supported d Q W)
    (hv : Supported d Q Y) (hd : Disjoint P Q) :
    Supported d Q (linkRec (A*X) Y W) ∧ Supported d Q (shortRec (A*X) Y W) := by
  have hc := polar_far ha hx hw.isUnit hs ht hu hd
  have he := polar_far ha hx hy.isUnit hs ht hv hd
  rw [short_last (ha.isUnit.mul hx) hy.isUnit hw.isUnit hy.isHermitian hw.isHermitian]
  exact ⟨support_prod (support_adj hc) he,support_prod
    (support_prod hc (support_prod hu (supported_inverse hv hy.isUnit))) (support_adj he)⟩

end Visible
end Barrier.Thermal


