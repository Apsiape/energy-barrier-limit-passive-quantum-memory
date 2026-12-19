import Barrier.WidePad
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
open TwoD TwoD.B
namespace Barrier.Wide
open Thermal Thermal.Band Propagation
open Planar Schatten Visible
set_option linter.unusedSectionVars false
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S} {h : Interaction d}
variable {μ : Micro} {L : ℕ} {periodic : Bool} {loc : S → Point μ L}
variable {R P U : Finset S} {i j : Fin μ.D} {a b : Point μ L} {x y : S} {M N : Finset S} {r s t u k g w m n l : ℕ} {p : ℝ}


def grade (periodic : Bool) (loc : S → Point μ L) (P : Finset S) (n : ℕ) (x : S) :=
  if hp : P.Nonempty then P.inf' hp (separation periodic loc x) else n+1

theorem grade_le (hn : r ≤ n) :
    grade periodic loc P n x ≤ r ↔ ∃ y ∈ P, Near periodic (loc y) (loc x) r := by
  unfold grade
  split
  · next hp =>
    constructor
    · intro he
      obtain ⟨y,hy,he'⟩ := Finset.exists_mem_eq_inf' hp (separation periodic loc x)
      rw [he'] at he
      exact ⟨y,hy,fun i => (Nat.cast_le (α := ℝ)).mp
        ((axis_depth periodic loc x y i).trans (Nat.cast_le.mpr he))⟩
    rintro ⟨y,hy,he⟩
    exact (Finset.inf'_le _ hy).trans (Finset.sup_le fun i _ => he i)
  · next hp =>
    simp [Finset.not_nonempty_iff_eq_empty.mp hp,show ¬ n+1 ≤ r by omega]

theorem grade_lip (periodic : Bool) (loc : S → Point μ L) (R P : Finset S) (n : ℕ) :
    Lipschitz periodic loc R (grade periodic loc P n) := by
  intro x _ y _ k he
  by_cases hp : P.Nonempty
  · simp only [grade,dite_eq_left hp]
    obtain ⟨z,hz,he'⟩ := Finset.exists_mem_eq_inf' hp (separation periodic loc y)
    rw [he']
    apply (Finset.inf'_le _ hz).trans
    apply Finset.sup_le
    intro i _
    have ht := (Nat.cast_le (α := ℝ)).mp (axis_depth periodic loc y z i)
    exact (axis_tri _ _ _ _).trans (Nat.add_le_add ht (by rw [axis_symmetric]; exact he i))
  simp [grade,hp]

theorem grade_pad (hn : r ≤ n) :
    below R (grade periodic loc P n) r = pad periodic loc R P r := by
  ext x
  rw [mem_below,mem_pad,grade_le hn]

end Barrier.Wide


