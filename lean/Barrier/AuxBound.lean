import Barrier.AuxRead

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


variable {τ : Op ((A × M) × S × B)} {ζ : Op (C × E)} {X : J → Op (Joint A M S C B E)}

theorem total_residual (hs : ∑ z, X z = paired (joinLeft τ) ζ) (Q : POVM M) :
    ∑ z, ∑ a, dropL (auxRead (X z) (Q.effect a)) = paired (dropL τ) ζ := by
  rw [Finset.sum_comm]
  simp_rw [← dropL_sum,← aux_read_sum,hs]
  rw [dropL_sum]
  exact aux_residual τ ζ Q

theorem total_aux_left (h : State ζ) (hs : ∑ z, X z = paired (joinLeft τ) ζ) (R : Op M) :
    ∑ z, dropR (dropR (joinLeft (ends (auxRead (X z) R)))) = steer (viewAM τ) R := by
  rw [← dropR_sum,← dropR_sum,← aux_left τ h R,← hs,aux_read_sum,ends_sum]
  congr 2
  ext i j
  simp [joinLeft,Matrix.sum_apply]

theorem aux_right (X : Op (Joint A M S C B E)) (Q : POVM M) :
    ∑ a, dropL (dropL (auxRead X (Q.effect a))) = dropL X := by
  rw [← keepAU_right X,← aux_forget X Q]
  have he (Z : Fin Q.count → Op ((A × B) × E)) : regroup (∑ i, Z i) = ∑ i, regroup (Z i) := by
    ext i j
    simp [regroup,Matrix.sum_apply]
  rw [he,dropL_sum]
  exact Finset.sum_congr rfl fun _ _ => (dropL_ends _).symm

theorem residual_pos (hx : ∀ z, (X z).PosSemidef) (Q : POVM M) (z : J) (a : Fin Q.count) :
    (dropL (auxRead (X z) (Q.effect a))).PosSemidef :=
  QIT.ptrR_posSemidef ((aux_positive (hx z) Q a).submatrix (Equiv.prodComm _ _))

/-- The entropy drop when measuring the selected M systems. The auxiliary
measurement can be any POVM, without a rank restriction. -/
theorem aux_accessible (ht : State τ) (h : State ζ) (hx : ∀ z, (X z).PosSemidef)
    (hs : ∑ z, X z = paired (joinLeft τ) ζ) (Q : POVM M)
    (ho : ∑ z, branchH (dropL (X z)) = EF (paired (joinLeft τ) ζ)) :
    (∑ z, (branchH (dropL (X z)) -
      ∑ a, branchH (dropL (dropL (auxRead (X z) (Q.effect a)))))) ≤
      EF (paired (joinLeft τ) ζ) - EF (paired (dropL τ) ζ) := by
  have hh := accessible (d := EF (paired (joinLeft τ) ζ) - EF (paired (dropL τ) ζ))
    (residual_pos hx Q) (ht.right.paired_state h) (total_residual hs Q)
  simp_rw [aux_right,ho] at hh
  exact hh le_rfl

/-- The block bound after measuring only the unused right systems.
The selected M measurement has been eliminated from the left side. -/
theorem few_cost (ht : State τ) (h : State ζ) (hx : ∀ z, (X z).PosSemidef)
    (hs : ∑ z, X z = paired (joinLeft τ) ζ) (Q : POVM M) (P : POVM E)
    (ho : ∑ z, branchH (dropL (X z)) = EF (paired (joinLeft τ) ζ)) :
    (∑ z, scoreAfter P (keepAU (X z))) ≤
      EF (paired (joinLeft τ) ζ) - EF (paired (dropL τ) ζ) +
      2 * ∑ a, branchH (steer (viewAM τ) (Q.effect a)) := by
  have hh := ensemble_information P
    (X := fun z a => joinLeft (ends (auxRead (X z) (Q.effect a))))
    (fun z a => (ends_positive (aux_positive (hx z) Q a)).submatrix (Equiv.prodAssoc _ _ _))
    (residual_pos hx Q) (ht.right.paired_state h) (total_residual hs Q) (fun _ _ => dropL_ends _)
  simp_rw [aux_forget,keepAU_right,ho,total_aux_left h hs] at hh
  exact hh

end Barrier


