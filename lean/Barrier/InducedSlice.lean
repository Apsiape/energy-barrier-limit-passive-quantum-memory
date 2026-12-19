import Barrier.InducedLocal
noncomputable section
open Matrix TwoD TwoD.B Set MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier.Induced
open Broad
open SquareTrace Schatten
set_option linter.unusedSectionVars false
variable {A B D : Type} [Fintype A] [Fintype B] [Fintype D]
  [DecidableEq A] [DecidableEq B] [DecidableEq D]
variable {ρ σ τ X Y T U V : Op A} {a b c u v s t p q r : ℝ}
variable {f g : ℝ → Op A}

open Block Propagation
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
variable {H η ξ : Alg d} {B₀ : Block.Circuit d} {m : ℝ} {k : ℕ}

open Thermal Thermal.Visible
open scoped ComplexConjugate
variable {I : Type} [Fintype I] {P Q R : Finset S} {z : ℂ}
variable {J K : I → Alg d} {W G L M N : Alg d}

open Example Thermal.Band
variable {Z : Alg d} {F : Finset S}
variable {μ : Micro} {n : ℕ} {loc : S → Point μ n} {periodic : Bool}
variable {ℓ : S → ℕ} {h : Interaction d}

def sector (e : D ≃ A × B) (i j : A) (M : Op D) : Op B :=
  M.submatrix (fun x => e.symm (i,x)) (fun x => e.symm (j,x))

theorem sectors_ext (e : D ≃ A × B) {M N : Op D} (h : ∀ i j, sector e i j M = sector e i j N) :
    M = N := by
  ext x y
  have he := congrArg (fun T : Op B => T (e x).2 (e y).2) (h (e x).1 (e y).1)
  simpa only [sector,submatrix_apply,Prod.mk.eta,Equiv.symm_apply_apply] using he

theorem sector_left (e : D ≃ A × B) (i j : A) (M : Op D) (X : Op B) :
    sector e i j (QIT.reindexHom e ((1:Op A) ⊗ₖ X) * M) = X * sector e i j M := by
  ext x y
  simp only [sector,submatrix_apply,Matrix.mul_apply]
  rw [← e.symm.sum_comp,Fintype.sum_prod_type]
  change (∑ u : A, ∑ v : B, ((1:Op A) ⊗ₖ X) (e (e.symm (i,x))) (e (e.symm (u,v))) *
    M (e.symm (u,v)) (e.symm (j,y))) = _
  simp [Matrix.one_apply]

theorem sector_right (e : D ≃ A × B) (i j : A) (M : Op D) (X : Op B) :
    sector e i j (M * QIT.reindexHom e ((1:Op A) ⊗ₖ X)) = sector e i j M * X := by
  ext x y
  simp only [sector,submatrix_apply,Matrix.mul_apply]
  rw [← e.symm.sum_comp,Fintype.sum_prod_type]
  change (∑ u : A, ∑ v : B, M (e.symm (i,x)) (e.symm (u,v)) *
    ((1:Op A) ⊗ₖ X) (e (e.symm (u,v))) (e (e.symm (j,y)))) = _
  simp [Matrix.one_apply]

theorem up_left (i j : Piece d Fᶜ) (M : Alg d) (X : Alg (sites d F)) :
    sector (split d F) i j (up d F X * M) = X * sector (split d F) i j M :=
  sector_left (split d F) i j M X

theorem up_right (i j : Piece d Fᶜ) (M : Alg d) (X : Alg (sites d F)) :
    sector (split d F) i j (M * up d F X) = sector (split d F) i j M * X :=
  sector_right (split d F) i j M X

end Barrier.Induced


