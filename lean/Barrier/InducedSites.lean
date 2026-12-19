import Barrier.BroadTransfer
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

abbrev sites (d : Sites S) (F : Finset S) : Sites ↥F where
  dim x := d.dim x.val
  pos x := d.pos x.val

def part (F P : Finset S) : Finset ↥F := Finset.univ.filter fun x : ↥F => x.val ∈ P

@[simp] theorem mem_part {x : ↥F} : x ∈ part F P ↔ x.val ∈ P := by simp [part]

def assemble (d : Sites S) (F : Finset S)
    (z : Piece d Fᶜ × Config (sites d F)) : Config d :=
  fun x => if hx : x ∈ F then z.2 ⟨x,hx⟩ else z.1 ⟨x,Finset.mem_compl.mpr hx⟩

def split (d : Sites S) (F : Finset S) :
    Config d ≃ Piece d Fᶜ × Config (sites d F) where
  toFun i := (restrictCfg Fᶜ i,restrictCfg F i)
  invFun := assemble d F
  left_inv i := by
    funext x
    by_cases hx : x ∈ F <;> simp [assemble,hx,restrictCfg]
  right_inv z := by
    apply Prod.ext
    · funext x
      simp [assemble,restrictCfg,Finset.mem_compl.mp x.property]
    funext x
    simp [assemble,restrictCfg,x.property]

def up (d : Sites S) (F : Finset S) :
    Alg (sites d F) →⋆ₐ[ℂ] Alg d :=
  (QIT.reindexHom (split d F)).comp QIT.oneKron

theorem up_eq (X : Alg (sites d F)) : up d F X = TwoD.embed d F X := by
  ext i j
  have he : restrictCfg Fᶜ i = restrictCfg Fᶜ j ↔ ∀ x ∉ F, i x = j x := by
    constructor
    · intro he x hx
      exact congrFun he ⟨x,Finset.mem_compl.mpr hx⟩
    · intro he
      funext x
      exact he _ (Finset.mem_compl.mp x.property)
  change (1:Op (Piece d Fᶜ)) (restrictCfg Fᶜ i) (restrictCfg Fᶜ j) *
    X (restrictCfg F i) (restrictCfg F j) = _
  simp only [Matrix.one_apply,he,ite_mul,one_mul,zero_mul,TwoD.embed,of_apply]
  rfl

def down (F : Finset S) (M : Alg d) : Alg (sites d F) :=
  M.submatrix (extendCfg F) (extendCfg F)

theorem down_up (X : Alg (sites d F)) : down F (up d F X) = X := by
  rw [up_eq]
  ext i j
  exact embed_entry F X i j

theorem up_inj (d : Sites S) (F : Finset S) : Function.Injective (up d F) :=
  Function.LeftInverse.injective (@down_up S _ _ d F)

theorem up_down (hs : Supported d F M) : up d F (down F M) = M := by
  obtain ⟨X,rfl⟩ := hs
  rw [← up_eq (d := d) (F := F) X,down_up]

theorem up_supp (X : Alg (sites d F)) : Supported d F (up d F X) := ⟨X,up_eq X⟩

end Barrier.Induced


