import Barrier.InducedSlice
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

theorem sector_dual (i j : Piece d Fᶜ) (M : Alg d) (K : I → Alg (sites d F)) :
    sector (split d F) i j (Block.dual (fun a => up d F (K a)) M) =
      Block.dual K (sector (split d F) i j M) := by
  have he (V : I → Alg d) : sector (split d F) i j (∑ a, V a) =
      ∑ a, sector (split d F) i j (V a) := by
    ext x y
    simp only [sector,submatrix_apply,Matrix.sum_apply]
  simp only [Block.dual,he,adj_map,up_right,up_left]

theorem lift_channel {K : I → Alg (sites d F)} (hp : P ⊆ F)
    (hk : Discards (part F P) (part F Q) K) :
    Discards P Q (fun a => up d F (K a)) := by
  refine ⟨?_,fun a => support_up (hk.localOp a),fun M => ?_⟩
  · simpa only [map_one,hk.unital] using up_dual K 1
  apply support_iff_miss.mpr
  intro x hx a b
  have hp' : x ∈ P := by simpa using hx
  let y : ↥F := ⟨x,hp hp'⟩
  let T := Block.dual (fun a => up d F (K a)) M
  change T * unitAt d y.val a b = unitAt d y.val a b * T
  rw [← lift_unit]
  apply sectors_ext (split d F)
  intro i j
  unfold T
  rw [up_right,up_left,sector_dual]
  have hy : y ∈ part F P := mem_part.mpr hp'
  exact (support_iff_miss.mp (hk.avoids _) y (by simpa using hy) a b).eq

end Barrier.Induced


