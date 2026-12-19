import Barrier.Few

noncomputable section
open Matrix TwoD Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]

open Filter Topology SquareTrace
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

variable {C D E F : Type} [Fintype C] [Fintype D] [Fintype E] [Fintype F]
  [DecidableEq C] [DecidableEq D] [DecidableEq E] [DecidableEq F]

theorem EF_no_copies {ρ : Op (A × B)} {ζ : Op (C × D)} (h : State ρ) (hz : State ζ) :
    EF (paired (copies ρ 0) ζ) = EF ζ := by
  rw [← ((h.copied 0).paired_state hz).EF_relabel (Equiv.uniqueProd C _).symm
    (Equiv.uniqueProd D _).symm]
  congr 1
  ext i j
  simp [paired,copies]

/-- Changing only the selected q positions. This estimate is uniform
in the size and state of all untouched factors. -/
theorem selected_factors {ρ : Op (A × S × B)} {ζ : Op (C × D)}
    (h : State ρ) (hz : State ζ) (q : ℕ) :
    0 ≤ EF (paired (copies (joinLeft ρ) q) ζ) - EF (paired (copies (dropL ρ) q) ζ) ∧
    EF (paired (copies (joinLeft ρ) q) ζ) - EF (paired (copies (dropL ρ) q) ζ) ≤
       q * fewError ρ := by
  induction q generalizing C D with
  | zero =>
    rw [EF_no_copies h.joinLeft hz,EF_no_copies h.right hz,sub_self,Nat.cast_zero,zero_mul]
    exact ⟨le_rfl,le_rfl⟩
  | succ q ih =>
    have hu := replace_one h ((h.joinLeft.copied q).paired_state hz)
    have hl := discard_formation h ((h.joinLeft.copied q).paired_state hz)
    rw [EF_flip h.right (h.joinLeft.copied q) hz] at hu hl
    rw [EF_with_cons h.joinLeft hz,EF_with_cons h.right hz,EF_flip h.right (h.right.copied q) hz,
      Nat.cast_succ]
    have hi := ih (h.right.paired_state hz)
    constructor <;> linarith [hi.1,hi.2]

theorem selected_block {ρ : Op (A × S × B)} (h : State ρ) (q k : ℕ) :
    EF (copies (joinLeft ρ) (q+k)) -
      EF (paired (copies (dropL ρ) q) (copies (joinLeft ρ) k)) ≤ q * fewError ρ := by
  let a : (Fin (q+k) → A × S) ≃ (Fin q → A × S) × (Fin k → A × S) := (Fin.appendEquiv q k).symm
  let b : (Fin (q+k) → B) ≃ (Fin q → B) × (Fin k → B) := (Fin.appendEquiv q k).symm
  have he : copies (joinLeft ρ) (q+k) =
      localPerm (paired (copies (joinLeft ρ) q) (copies (joinLeft ρ) k)) a b := by
    ext i j
    exact Fin.prod_univ_add (fun z => joinLeft ρ (i.1 z,i.2 z) (j.1 z,j.2 z))
  rw [he,localPerm,((h.joinLeft.copied q).paired_state (h.joinLeft.copied k)).EF_relabel]
  exact (selected_factors h (h.joinLeft.copied k) q).2

end Barrier


