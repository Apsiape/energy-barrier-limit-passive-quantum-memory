import Barrier.InducedOrder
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

theorem lift_site (x : ↥F) (A : Op (Local (sites d F) x)) :
    up d F (site (sites d F) x A) = site d x.val A := by
  rw [up_eq]
  ext i j
  have he : (∀ y, y ≠ x.val → i y = j y) ↔
      (∀ y ∉ F, i y = j y) ∧ (∀ y : ↥F, y ≠ x → i y.val = j y.val) := by
    constructor
    · intro h
      exact ⟨fun y hy => h y (by rintro rfl; exact hy x.property),
        fun y hy => h _ (fun e => hy (Subtype.ext e))⟩
    · rintro ⟨h₁,h₂⟩ y hy
      by_cases hf : y ∈ F
      · exact h₂ ⟨y,hf⟩ (fun e => hy (congrArg Subtype.val e))
      exact h₁ _ hf
  simp only [TwoD.embed,site,of_apply,he,ite_and]

theorem lift_unit (x : ↥F) (a b : Local (sites d F) x) :
    up d F (unitAt (sites d F) x a b) = unitAt d x.val a b := lift_site x _

theorem support_up {X : Alg (sites d F)} (hs : Supported (sites d F) (part F P) X) :
    Supported d P (up d F X) := by
  apply support_iff_miss.mpr
  intro x hx
  by_cases hf : x ∈ F
  · let y : ↥F := ⟨x,hf⟩
    intro a b
    have he := support_iff_miss.mp hs y (mt mem_part.mp hx) a b
    change up d F X * unitAt d y.val a b = unitAt d y.val a b * up d F X
    rw [← lift_unit,← map_mul,← map_mul,he.eq]
  exact support_iff_miss.mp (up_supp X) x hf

theorem support_down (hf : Supported d F M) (hs : Supported d P M) :
    Supported (sites d F) (part F P) (down F M) := by
  apply support_iff_miss.mpr
  intro x hx a b
  apply (up_inj d F)
  rw [map_mul,map_mul,lift_unit,up_down hf]
  exact (support_iff_miss.mp hs x.val (mt mem_part.mpr hx) a b).eq

end Barrier.Induced


