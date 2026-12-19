import Barrier.PhysicalDepth
import Barrier.WitnessBasis

noncomputable section
open Matrix TwoD Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]

open TwoD.B Schatten
namespace Ancilla
variable {d : Sites S} {P Q : Finset S} {h : Interaction d}
variable {μ : Micro} {L : ℕ} {periodic : Bool} {loc : S → Point μ L}
variable [Nonempty A]


/-- The extra inactive register is indexed by none. -/
def sites (A : Type) [Fintype A] [Nonempty A] (d : Sites S) : Sites (Option S) where
  dim
    | none => Fintype.card A
    | some x => d.dim x
  pos
    | none => Fintype.card_pos
    | some x => d.pos x

def split (A : Type) [Fintype A] [Nonempty A] (d : Sites S) :
    Config (sites A d) ≃ A × Config d where
  toFun i := ((Fintype.equivFin A).symm (i none),fun x => i (some x))
  invFun z
    | none => Fintype.equivFin A z.1
    | some x => z.2 x
  left_inv i := by
    funext x
    cases x with
    | none => exact Equiv.apply_symm_apply (Fintype.equivFin A) _
    | some => rfl
  right_inv z := Prod.ext ((Fintype.equivFin A).symm_apply_apply _) rfl

def liftOp (A : Type) [Fintype A] [DecidableEq A] [Nonempty A] (d : Sites S) :
    Alg d →⋆ₐ[ℂ] Alg (sites A d) :=
  (QIT.reindexHom (split A d)).comp QIT.oneKron

theorem lift_apply (X : Alg d) (i j : Config (sites A d)) :
    liftOp A d X i j = if i none = j none then X (fun x => i (some x)) (fun x => j (some x)) else 0 := by
  change (1 : Op A) ((Fintype.equivFin A).symm (i none)) ((Fintype.equivFin A).symm (j none)) *
    X (fun x => i (some x)) (fun x => j (some x)) = _
  have he : (Fintype.equivFin A).symm (i none) = (Fintype.equivFin A).symm (j none) ↔
      i none = j none := (Fintype.equivFin A).symm.injective.eq_iff
  simp [Matrix.one_apply,he]

def here (P : Finset S) : Finset (Option S) := P.image some

@[simp] theorem mem_here {x : S} : some x ∈ here P ↔ x ∈ P := by simp [here]

@[simp] theorem none_out : (none : Option S) ∉ here P := by simp [here]

@[simp] theorem card_here (P : Finset S) : (here P).card = P.card :=
  Finset.card_image_of_injective _ (Option.some_injective _)

theorem here_mono (hp : P ⊆ Q) : here P ⊆ here Q := Finset.image_mono some hp

def piece (P : Finset S) (i : Piece (sites A d) (here P)) : Piece d P :=
  fun x => i ⟨some x.val,mem_here.mpr x.property⟩

theorem lift_embed (A : Type) [Fintype A] [DecidableEq A] [Nonempty A]
    (P : Finset S) (X : Op (Piece d P)) :
    liftOp A d (embed d P X) =
      embed (sites A d) (here P) (X.submatrix (piece P) (piece P)) := by
  ext i j
  rw [lift_apply]
  have he : (∀ x ∉ here P, i x = j x) ↔ i none = j none ∧
      ∀ x ∉ P, i (some x) = j (some x) := by
    constructor
    · exact fun h => ⟨h none none_out,fun x hx => h _ (mt mem_here.mp hx)⟩
    rintro ⟨hn,hs⟩ (_|x) hx
    · exact hn
    exact hs x (mt mem_here.mpr hx)
  simp only [embed,of_apply,he,submatrix_apply,ite_and]
  rfl

end Ancilla
end Barrier

