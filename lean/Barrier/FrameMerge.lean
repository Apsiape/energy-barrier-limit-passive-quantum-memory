import Barrier.FrameMid
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
open TwoD TwoD.B
namespace Barrier.Thermal.Band
open Planar Schatten Visible
set_option linter.unusedSectionVars false
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S} {h : Interaction d}
variable {μ : Micro} {L : ℕ} {periodic : Bool} {loc : S → Point μ L}
variable {R P U : Finset S} {i : Bool} {a b x y : Fin L} {r s t u k g w : ℕ}

variable {p V : ℝ} {l n m j : ℕ} {J : Finset S}

namespace Frame
variable {E : Bool → Bool → Fin L} {d₁ d₂ : Bool} {z : S}

variable {e : Bool → Fin L}

def separate (periodic : Bool) (e : Bool → Fin L) (s w : ℕ) : Prop :=
  2*(s+w) < distAxis periodic (e false) (e true)

def keep (periodic : Bool) (e : Bool → Fin L) (s w : ℕ) (j : Bool) :=
  j = false ∨ separate periodic e s w

def breadth (periodic : Bool) (e : Bool → Fin L) (s w : ℕ) :=
  if separate periodic e s w then s else reach s w

theorem breadth_le (periodic : Bool) (e : Bool → Fin L) (s w : ℕ) :
    breadth periodic e s w ≤ reach s w := by
  unfold breadth reach
  split <;> omega

theorem merge (w : ℕ) (hx : edge periodic e s x) :
    ∃ j, keep periodic e s w j ∧ distAxis periodic (e j) x ≤ breadth periodic e s w := by
  obtain ⟨j,hj⟩ := hx
  by_cases he : separate periodic e s w
  · exact ⟨j,Or.inr he,by rwa [breadth,ite_eq_left he]⟩
  refine ⟨false,Or.inl rfl,?_⟩
  rw [breadth,ite_eq_right he,reach]
  unfold separate at he
  cases j with
  | false => omega
  | true => have := axis_tri periodic (e false) (e true) x; omega

theorem distinct (h₁ : keep periodic e s w d₁) (h₂ : keep periodic e s w d₂)
    (hx : distAxis periodic (e d₁) x ≤ breadth periodic e s w+w)
    (hy : distAxis periodic (e d₂) x ≤ breadth periodic e s w+w) :
    d₁ = d₂ := by
  by_contra hd
  have he : separate periodic e s w :=
    h₁.elim (fun h => h₂.elim (fun h' => (hd (h.trans h'.symm)).elim) id) id
  rw [breadth,ite_eq_left he] at hx hy
  unfold separate at he
  have h₃ := axis_tri periodic (e false) x (e true)
  rw [axis_symmetric periodic x (e true)] at h₃
  cases d₁ <;> cases d₂ <;> simp at hd <;> omega

end Frame

end Barrier.Thermal.Band


