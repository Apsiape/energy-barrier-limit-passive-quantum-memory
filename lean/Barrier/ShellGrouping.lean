import Barrier.ShellRegister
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

def gap (X Y : Finset S) := (Yᶜ ∪ X)ᶜ

theorem mem_gap {i : S} : i ∈ gap X Y ↔ i ∈ Y ∧ i ∉ X := by
  simp [gap]

namespace Register

def expand (a : Register d X A) (b : Register d (gap X Y) B) (hx : X ⊆ Y) :
    Register d Y (A × B) :=
  a.pair b (Finset.disjoint_left.mpr fun _ hi hj => (mem_gap.mp hj).2 hi)
    (by intro i; rw [mem_gap]; have h : i ∈ X → i ∈ Y := fun e => hx e; tauto)

def extend (b : Register d (gap X Y) B) (c : Register d Yᶜ C) (hx : X ⊆ Y) :
    Register d Xᶜ (B × C) :=
  b.pair c (Finset.disjoint_left.mpr fun _ hi hj => Finset.mem_compl.mp hj (mem_gap.mp hi).1)
    (by intro i; simp only [mem_gap,Finset.mem_compl]; have h : i ∈ X → i ∈ Y := fun e => hx e
        tauto)

def division (a : Register d X A) (b : Register d Xᶜ B) : Config d ≃ A × B :=
  (a.pair b (outside (Finset.Subset.refl X)) (P := Finset.univ) (by intro i;simp; exact em _)).total

def group (a : Register d X A) (b : Register d Xᶜ B) (ρ : Alg d) :=
  ρ.submatrix (a.division b).symm (a.division b).symm

theorem state (a : Register d X A) (b : Register d Xᶜ B) (hρ : State ρ) :
    State (a.group b ρ) := hρ.relabel _

theorem join (a : Register d X A) (b : Register d (gap X Y) B) (c : Register d Yᶜ C)
    (hx : X ⊆ Y) (ρ : Alg d) :
    joinLeft (a.group (b.extend c hx) ρ) = (a.expand b hx).group c ρ := by
  have he : a.division (b.extend c hx) =
      ((a.expand b hx).division c).trans (Equiv.prodAssoc A B C) := by
    ext x <;> rfl
  unfold group joinLeft
  rw [he]
  rfl

theorem cmi_eq (a : Register d X A) (b : Register d (gap X Y) B) (c : Register d Yᶜ C)
    (hx : X ⊆ Y) (hρ : State ρ) :
    cmi (a.group (b.extend c hx) ρ) = info ρ hx := by
  let e := cut d hx
  let f := flipCutEquiv (Piece d Yᶜ) (Piece d (gap X Y)) (Piece d X)
  let g := a.naming.symm.prodCongr (b.naming.symm.prodCongr c.naming.symm)
  have he : a.division (b.extend c hx) = (g.trans (f.trans e)).symm := by
    apply Equiv.ext
    intro x
    exact Prod.ext (a.naming_read x).symm
      (Prod.ext (b.naming_read x).symm (c.naming_read x).symm)
  have hs := hρ.relabel e
  have h₁ := cmi_relabel hs.flipCut a.naming.symm b.naming.symm c.naming.symm
  have h₂ := h₁.trans (cmi_flip hs)
  unfold group
  rw [he]
  exact h₂

end Register

end Barrier.Shell


