import Barrier.AttachSites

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


def terms (A : Type) [Fintype A] [DecidableEq A] [Nonempty A] (h : Interaction d) :
    Interaction (sites A d) where
  count := h.count
  supp i := here (h.supp i)
  term i := liftOp A d (h.term i)
  herm i := (h.herm i).isSelfAdjoint.map _
  localTerm i := by
    obtain ⟨X,hX⟩ := h.localTerm i
    rw [hX]
    exact ⟨_,lift_embed _ _ _⟩

theorem terms_energy (A : Type) [Fintype A] [DecidableEq A] [Nonempty A] (h : Interaction d) :
    energy (terms A h) = liftOp A d (energy h) := by
  rw [energy,energy,map_sum]
  rfl

@[simp] theorem incidence_some (x : S) :
    incidence (terms A h) (some x) = incidence h x := by simp [incidence,terms]; rfl

@[simp] theorem incidence_none : incidence (terms A h) none = 0 := by simp [incidence,terms]

def tests (A : Type) [Fintype A] [Nonempty A] (F : Tests d) : Tests (sites A d) where
  F
    | none => (Example.standardTests (sites A d)).F none
    | some x => F.F x
  herm
    | none => (Example.standardTests (sites A d)).herm none
    | some x => F.herm x
  ortho
    | none => (Example.standardTests (sites A d)).ortho none
    | some x => F.ortho x

theorem lift_site (A : Type) [Fintype A] [DecidableEq A] [Nonempty A]
    (x : S) (X : Op (Local d x)) :
    liftOp A d (site d x X) = site (sites A d) (some x) X := by
  ext i j
  rw [lift_apply]
  have he : (∀ y, y ≠ some x → i y = j y) ↔ i none = j none ∧
      ∀ y, y ≠ x → i (some y) = j (some y) := by
    constructor
    · exact fun h => ⟨h none (by simp),fun y hy => h _ (by simpa)⟩
    rintro ⟨hn,hs⟩ (_|y) hy
    · exact hn
    exact hs y (by simpa using hy)
  simp only [site,of_apply,he,ite_and]
  rfl

theorem lift_letter (A : Type) [Fintype A] [DecidableEq A] [Nonempty A]
    (F : Tests d) (x : S) (k : Labels d x) :
    liftOp A d (letter F x k) = letter (tests A F) (some x) k := lift_site A _ _

end Ancilla
end Barrier

