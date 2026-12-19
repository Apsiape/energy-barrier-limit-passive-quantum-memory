import Barrier.ShellOuter
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
open TwoD TwoD.B
namespace Barrier.Shell
open Schatten Propagation SquareTrace
set_option linter.unusedSectionVars false
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S} {h : Interaction d}
variable {μ : Micro} {L : ℕ} {periodic : Bool} {loc : S → Point μ L}
variable {R P X Y Q F : Finset S} {w u v : ℝ} {i j m : ℕ} {ρ σ : Alg d}

variable {A B C D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]

variable {Z : Finset S}
open Register

def core (h₁ : X ⊆ Y) (h₂ : Y ⊆ Z) (a : Register d X A)
    (b : Register d (gap X Y) B) (c : Register d (gap Y Z) C) :
    Register d Z (A × B × C) :=
  a.expand (b.pair c
    (Finset.disjoint_left.mpr fun _ hi hj => (mem_gap.mp hj).2 (mem_gap.mp hi).1)
    (by
      intro i
      simp only [mem_gap]
      have : i ∈ X → i ∈ Y := fun hi => h₁ hi
      have : i ∈ Y → i ∈ Z := fun hi => h₂ hi
      tauto)) (h₁.trans h₂)

theorem core_ends (h₁ : X ⊆ Y) (h₂ : Y ⊆ Z) (a : Register d X A)
    (b : Register d (gap X Y) B) (c : Register d (gap Y Z) C)
    (f : Register d Zᶜ D) (ρ : Alg d) :
    ends (regroup ((core h₁ h₂ a b c).group f ρ)) =
      ends (ends (triple h₁ h₂ a b c f ρ)) := by
  let e := (Equiv.prodAssoc A (B × C) D).trans
    ((Equiv.refl A).prodCongr (Equiv.prodAssoc B C D))
  have he : (core h₁ h₂ a b c).division f =
      (a.division (b.extend (c.extend f h₂) h₁)).trans e.symm := by
    apply Equiv.ext
    intro x
    rfl
  unfold triple group
  rw [he]
  ext i j
  simp only [regroup,ends,of_apply,submatrix_apply,Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  rfl

end Barrier.Shell


