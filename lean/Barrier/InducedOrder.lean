import Barrier.InducedSites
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

theorem down_pd (F : Finset S) (hx : M.PosDef) : (down F M).PosDef :=
  hx.submatrix (Function.LeftInverse.injective (restrict_extend (d := d) F))

theorem reflect_le {X Y : Alg (sites d F)} (he : up d F X ≤ up d F Y) : X ≤ Y := by
  rw [Matrix.le_iff,← map_sub] at he
  rw [Matrix.le_iff,← down_up (Y-X)]
  exact he.submatrix _

theorem up_smul (X : Alg (sites d F)) (b : ℝ) :
    up d F (b • X) = b • up d F X := by
  rw [← Complex.coe_smul,map_smul,Complex.coe_smul]

theorem norm_down (hs : Supported d F M) : ‖down F M‖ ≤ ‖M‖ := by
  apply norm_of_gram _ _ (norm_nonneg _)
  apply reflect_le (d := d) (F := F)
  rw [map_mul,← adj_map,up_smul,map_one,up_down hs]
  exact gram_bound _ _ le_rfl

theorem up_inv {X : Alg (sites d F)} (hx : IsUnit X) :
    (up d F X)⁻¹ = up d F X⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [← map_mul,inv_r hx,map_one]

theorem up_sn (hp : 1 < p) (X : Alg (sites d F)) :
    sn p (up d F X) = sn p (1:Op (Piece d Fᶜ)) * sn p X := by
  change sn p (QIT.reindexHom (split d F) ((1:Op (Piece d Fᶜ)) ⊗ₖ X)) = _
  rw [sn_relabel _ (zero_lt_one.trans hp),sn_tensor hp]

theorem up_dual (K : I → Alg (sites d F)) (X : Alg (sites d F)) :
    Block.dual (fun i => up d F (K i)) (up d F X) = up d F (Block.dual K X) := by
  simp only [Block.dual,map_sum,map_mul,adj_map]

end Barrier.Induced


