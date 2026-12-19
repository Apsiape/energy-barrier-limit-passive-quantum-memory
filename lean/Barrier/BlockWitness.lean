import Barrier.GroupSelected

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

variable {M : Type} [Fintype M] [DecidableEq M]


variable {U : Type} [Fintype U] [DecidableEq U] {ψ : Op (A × M × S × U × B)}

abbrev Chosen (A M S U C E : Type) (q : ℕ) :=
  Joint (Fin q → A) (Fin q → M) (Fin q → S) C (Fin q → U) E

/-- The block inequality of §5. The classical index z can come from
any optimal decomposition in the indicated ordering. P measures only
the unused right systems. -/
theorem few_cost_copies (hp : Pure ψ) {ζ : Op (C × E)} (hz : State ζ)
    {q : ℕ} {X : J → Op (Chosen A M S U C E q)}
    (hx : ∀ z, (X z).PosSemidef)
    (hs : ∑ z, X z = paired (joinLeft (selected (amsu ψ) q)) ζ)
    (ho : ∑ z, branchH (dropL (X z)) = EF (paired (joinLeft (selected (amsu ψ) q)) ζ))
    (P : POVM E) :
    (∑ z, scoreAfter P (keepAU (X z))) ≤
      q * fewError (amsu ψ) + 2 * EF (copies (ends ψ) q) := by
  obtain ⟨Q,hQ⟩ := optimal_aux_block hp q
  have ht := hp.1.amsu_state
  have h := few_cost (ht.selected_state q) hz hx hs Q P ho
  rw [selected_left,amsu_view] at h
  rw [← hQ]
  exact h.trans (add_le_add (selected_gap ht hz q) le_rfl)

theorem few_ensemble (hp : Pure ψ) {ζ : Op (C × E)} (hz : State ζ) (q : ℕ) :
    ∃ (n : ℕ) (X : Fin n → Op (Chosen A M S U C E q)),
      (∀ z, (X z).PosSemidef) ∧ (∑ z, X z = paired (joinLeft (selected (amsu ψ) q)) ζ) ∧
      ∀ P : POVM E, (∑ z, scoreAfter P (keepAU (X z))) ≤
        q * fewError (amsu ψ) + 2 * EF (copies (ends ψ) q) := by
  obtain ⟨n,X,hx,hs,ho⟩ := optimal_branches
    (((hp.1.amsu_state.selected_state q).joinLeft).paired_state hz)
  exact ⟨n,X,hx,hs,few_cost_copies hp hz hx hs ho⟩

end Barrier


