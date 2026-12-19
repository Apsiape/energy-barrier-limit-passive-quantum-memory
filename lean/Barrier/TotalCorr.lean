import Barrier.CondPairs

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

variable {q : ℕ}

theorem H_positive_relabel {X : Op A} (h : X.PosSemidef) (e : B ≃ A) :
    H (X.submatrix e e) = H X := by
  rcases mass_pos_or_zero h with hp|hz
  · have he := H_relabel (unscale_state h hp) e
    rw [show ((mass X)⁻¹ • X).submatrix e e = (mass X)⁻¹ • X.submatrix e e by rfl,
      H_scale (h.submatrix _).isHermitian,H_scale h.isHermitian,QIT.trace_submatrix_equiv',
      add_left_inj] at he
    exact mul_left_cancel₀ (inv_ne_zero hp.ne') he
  · subst X
    rw [show (0 : Op A).submatrix e e = 0 by rfl,H_null,H_null]

theorem cond_relabel_pos {ρ : Op (A × B)} (h : ρ.PosSemidef) (a : C ≃ A) (b : D ≃ B) :
    conditional (localPerm ρ a b) = conditional ρ := by
  have ht : (dropR ρ).PosSemidef := QIT.ptrR_posSemidef h
  rw [conditional,conditional,dropR_localPerm,H_positive_relabel ht,localPerm,H_positive_relabel h]

theorem conditional_pairs {X : Op (Registers A B q)} (h : X.PosSemidef) :
    conditional X ≤ ∑ i, conditional (matchedPair X i) := by
  induction q with
  | zero =>
    have he : dropR X = X.submatrix (Equiv.prodUnique _ _).symm (Equiv.prodUnique _ _).symm := by
      ext i j
      simp [dropR]
    rw [conditional,he,H_positive_relabel h,sub_self]
    simp
  | succ q ih =>
    let a := (uncons A q).symm
    let b := (uncons B q).symm
    let Y := localPerm X a b
    have hy : Y.PosSemidef := h.submatrix _
    have he : crossPairs Y = X.submatrix (joinPair A B q) (joinPair A B q) := rfl
    have ht : dropR (crossPairs Y) = matchedPair X 0 := by
      ext i j
      rw [matched_zero,he]
      rfl
    have hr : dropL (crossPairs Y) = trimPair X := by rw [he]; rfl
    have hu : (trimPair X).PosSemidef := by
      rw [← hr,he]
      exact QIT.ptrR_posSemidef ((h.submatrix _).submatrix (Equiv.prodComm _ _))
    have hb := conditional_two_pos hy
    rw [ht,hr,show conditional Y = conditional X from cond_relabel_pos h a b] at hb
    rw [Fin.sum_univ_succ]
    simp_rw [matched_succ]
    exact hb.trans (add_le_add le_rfl (ih hu))

/-- Entropy deficit of the U marginal in an individual classical branch. -/
def rightDeficit (X : Op (Registers A B q)) :=
  (∑ i, branchH (dropL (matchedPair X i))) - branchH (dropL X)

theorem contribution_pairs {X : Op (Registers A B q)} (h : X.PosSemidef) :
    (∑ i, contribution (matchedPair X i)) ≤ contribution X + rightDeficit X := by
  simp_rw [contribution_eq]
  rw [Finset.sum_sub_distrib,rightDeficit]
  linarith [conditional_pairs h]

end Barrier


