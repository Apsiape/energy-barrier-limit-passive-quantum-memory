import Barrier.Recover

noncomputable section
open Matrix TwoD Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]

open Filter Topology SquareTrace
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

variable {ρ : Op (A × S × B)}

def restoreK (ρ : Op (A × S × B)) (t : ℝ) :=
  mpow (leftTwo ρ) (edgePoint t) *
    QIT.oneKron (mpow (dropR (dropL ρ)) (-edgePoint t))

theorem restore_iso (h : State ρ) (hp : ρ.PosDef) (t : ℝ) :
    dropL ((restoreK ρ t)ᴴ * restoreK ρ t) = 1 := by
  rw [← slice_gram]
  simp_rw [restoreK,section_S']
  exact (emitA_stationary h hp t).iso

theorem restore_identity (h : State ρ) (hp : ρ.PosDef) (t : ℝ) :
    joinLeft (backwardOrder ρ t * (backwardOrder ρ t)ᴴ) =
      liftLeft (Example.packChannel _ (leftColumn_iso (restore_iso h hp t))) (dropL ρ) := by
  let K := restoreK ρ t
  let Y := mpow (dropL ρ) (edgePoint t)
  have he : backwardOrder ρ t = onAS B K * onSB A Y := by
    unfold K restoreK
    rw [map_mul]
    rfl
  rw [he,conjTranspose_mul,adj_map (onSB A),← Matrix.mul_assoc,
    Matrix.mul_assoc (onAS B K),← map_mul,show Y * Yᴴ = dropL ρ from
      mpow_gram' (h.full_marginals hp).2.1 t]
  exact recover_gram (restore_iso h hp t) _

/-- Recovery from the second ordered product. Only the trace distance
estimate needed for the selected factors is asserted. -/
theorem recover_left (h : State ρ) (hp : ρ.PosDef) :
    ∃ F : Channel S (A × S),
      variation (joinLeft ρ) (liftLeft F (dropL ρ)) ≤ 2 * Real.sqrt (cmi ρ) := by
  obtain ⟨t,_,_,hb⟩ := two_orders h hp
  let F := Example.packChannel _ (leftColumn_iso (restore_iso h hp t))
  have hg : State (backwardOrder ρ t * (backwardOrder ρ t)ᴴ) := by
    have hr := h.right.liftLeft F
    unfold F at hr
    rw [← restore_identity h hp] at hr
    exact hr.relabel (Equiv.prodAssoc A S B).symm
  refine ⟨F,?_⟩
  unfold F
  rw [← restore_identity h hp,joinLeft,joinLeft,variation_relabel]
  exact (variation_gram h hg (mpow_gram' hp t) rfl).trans hb

end Barrier


