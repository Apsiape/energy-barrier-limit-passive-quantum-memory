import Barrier.FrameBands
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

def reach (s w : ℕ) := 3*s+2*w
def trim (s w : ℕ) := reach s w+3*w
def half (e : Bool → Fin L) := ((e true).val-(e false).val)/2
def mid (e : Bool → Fin L) : Fin L :=
  ⟨((e false).val+(e true).val)/2,by have := (e false).isLt; have := (e true).isLt; omega⟩
def radius (e : Bool → Fin L) (s w : ℕ) := half e - trim s w

theorem mid_covers (hw : 0 < w) (hx : span periodic e s x)
    (he : ¬edge periodic e (trim s w+1) x) :
    trim s w ≤ half e ∧ distAxis periodic (mid e) x ≤ radius e s w := by
  have h₀ : trim s w+1 < distAxis periodic (e false) x :=
    lt_of_not_ge fun h => he ⟨false,h⟩
  have h₁ : trim s w+1 < distAxis periodic (e true) x :=
    lt_of_not_ge fun h => he ⟨true,h⟩
  rcases hx with ⟨j,hj⟩|⟨h₂,h₃⟩
  · exact (he ⟨j,hj.trans (by unfold trim reach; omega)⟩).elim
  have h₄ : (e false).val+trim s w+1 < x.val := by
    by_contra! h
    exact h₀.not_ge (distAxis_le (by omega) (by omega))
  have h₅ : x.val+trim s w+1 < (e true).val := by
    by_contra! h
    exact h₁.not_ge (distAxis_le (by omega) (by omega))
  constructor
  · unfold half; omega
  apply distAxis_le <;> simp only [mid,radius,half] <;> omega

theorem mid_inside (hw : 0 < w) (ha : trim s w ≤ half e) :
    (e false).val+(reach s w+w)+(radius e s w+w) < (mid e).val ∧
    (mid e).val+(radius e s w+w)+(reach s w+w) < (e true).val := by
  simp only [mid,radius,half,trim] at ha ⊢
  omega

theorem middle_far (hw : 0 < w) (ha : trim s w ≤ half e)
    (hx : distAxis periodic (mid e) x ≤ radius e s w+w) (j : Bool) :
    reach s w+w < distAxis periodic (e j) x := by
  have hi := mid_inside hw ha
  obtain ⟨h₁,h₂⟩ := (distAxis_iff
    (by omega : radius e s w+w ≤ (mid e).val)
    (by have := (e true).isLt;omega)).mp hx
  have h₃ : (e false).val+(reach s w+w) < x.val := by omega
  have h₄ : x.val+(reach s w+w) < (e true).val := by omega
  have := (e true).isLt
  have := (e false).isLt
  cases periodic <;> cases j <;> simp only [distAxis,cycleDist,Bool.false_eq_true,
    ite_false,ite_true] <;> omega

end Frame

end Barrier.Thermal.Band


