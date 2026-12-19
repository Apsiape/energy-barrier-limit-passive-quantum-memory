import Barrier.PlanarIntersection

noncomputable section
open Matrix TwoD TwoD.B
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier.Planar
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
set_option linter.unusedSectionVars false

variable {μ : Micro} {L : ℕ} {periodic : Bool} {loc : S → Point μ L}


/-- Length in the integers or in the quotient by the side length. -/
def lengths (periodic : Bool) (L : ℕ) (x : ℤ) : Set ℕ :=
  {n | ∃ k : ℤ, (periodic = true ∨ k = 0) ∧ (x + k*L).natAbs = n}

def spanLen (periodic : Bool) (L : ℕ) (x : ℤ) := sInf (lengths periodic L x)

theorem span_attain (periodic : Bool) (L : ℕ) (x : ℤ) :
    ∃ k : ℤ, (periodic = true ∨ k = 0) ∧ (x + k*L).natAbs = spanLen periodic L x := by
  have he : (lengths periodic L x).Nonempty := ⟨_,0,Or.inr rfl,rfl⟩
  exact Nat.sInf_mem he

theorem span_le (L : ℕ) (x : ℤ) {k : ℤ} (hk : periodic = true ∨ k = 0) :
    spanLen periodic L x ≤ (x + k*L).natAbs :=
  Nat.sInf_le (show (x + k*L).natAbs ∈ lengths periodic L x from ⟨k,hk,rfl⟩)

theorem span_abs (periodic : Bool) (L : ℕ) (x : ℤ) :
    spanLen periodic L x ≤ x.natAbs := by
  simpa using span_le (periodic := periodic) L x (k := 0) (Or.inr rfl)

theorem span_add (periodic : Bool) (L : ℕ) (x y : ℤ) :
    spanLen periodic L (x+y) ≤ spanLen periodic L x + spanLen periodic L y := by
  obtain ⟨k,hk,he⟩ := span_attain periodic L x
  obtain ⟨j,hj,hg⟩ := span_attain periodic L y
  have hh : periodic = true ∨ k+j = 0 := by
    by_cases hp : periodic = true
    · exact Or.inl hp
    right
    rw [hk.resolve_left hp,hj.resolve_left hp,add_zero]
  apply (span_le L _ hh).trans
  rw [show x+y+(k+j)*L = (x+k*L)+(y+j*L) by ring,← he,← hg]
  exact Int.natAbs_add_le _ _

theorem span_neg (periodic : Bool) (L : ℕ) (x : ℤ) :
    spanLen periodic L (-x) = spanLen periodic L x := by
  have hl (y : ℤ) : spanLen periodic L (-y) ≤ spanLen periodic L y := by
    obtain ⟨k,hk,he⟩ := span_attain periodic L y
    apply (span_le L _ (k := -k) (hk.imp_right (by simp))).trans
    rw [neg_mul,← neg_add,Int.natAbs_neg,he]
  exact le_antisymm (hl x) (by simpa using hl (-x))

theorem span_sub (periodic : Bool) (L : ℕ) (x y : ℤ) :
    spanLen periodic L (x-y) ≤ spanLen periodic L x + spanLen periodic L y := by
  simpa only [sub_eq_add_neg,span_neg] using span_add periodic L x (-y)

theorem span_shift (periodic : Bool) (L : ℕ) (x y : ℤ) :
    spanLen periodic L x ≤ spanLen periodic L y + spanLen periodic L (x-y) := by
  simpa only [add_sub_cancel] using span_add periodic L y (x-y)

end Barrier.Planar

