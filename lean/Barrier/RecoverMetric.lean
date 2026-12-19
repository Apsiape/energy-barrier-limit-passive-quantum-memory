import Barrier.PurifiedMaps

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


variable {ρ : Op (A × S × B)}

theorem recover_purified (h : State ρ) (hp : ρ.PosDef) :
    ∃ F : Channel S (A × S),
      purified (joinLeft ρ) (liftLeft F (dropL ρ)) ≤ 2 * Real.sqrt (cmi ρ) := by
  obtain ⟨t,_,_,hb⟩ := two_orders h hp
  let F := Example.packChannel _ (leftColumn_iso (restore_iso h hp t))
  have hg : State (backwardOrder ρ t * (backwardOrder ρ t)ᴴ) := by
    have hr := h.right.liftLeft F
    unfold F at hr
    rw [← restore_identity h hp] at hr
    exact hr.relabel (Equiv.prodAssoc A S B).symm
  refine ⟨F,?_⟩
  unfold F
  rw [← restore_identity h hp]
  exact (purified_relabel h hg (Equiv.prodAssoc A S B)).trans
    ((purified_gram h hg (mpow_gram' hp t) rfl).trans hb)

/-- A lower bound valid for every recovered state passes through
faithful approximation. The recovery map can vary along the path. -/
theorem recover_inf (h : State ρ) {y : ℝ}
    (hy : ∀ F : Channel S (A × S), y ≤ purified (joinLeft ρ) (liftLeft F (dropL ρ))) :
    y ≤ 2 * Real.sqrt (cmi ρ) := by
  obtain ⟨f,hf,hs⟩ := faithful_path h
  have ht := hs.mono fun _ hx => hx.1
  have hc := (state_limit h cmi_continuousOn hf ht).sqrt
  have hp := purified_tendsto h hf ht
  have hz := (hp.add (hc.const_mul 2)).add hp
  rw [zero_add,add_zero] at hz
  apply ge_of_tendsto hz
  filter_upwards [hs] with x hx
  obtain ⟨F,hF⟩ := recover_purified hx.1 hx.2
  have hr := h.right.liftLeft F
  have hu := hx.1.right.liftLeft F
  have h₁ := purified_triangle h.joinLeft hx.1.joinLeft hu
  have h₂ := purified_triangle h.joinLeft hu hr
  have h₃ := purified_relabel h hx.1 (Equiv.prodAssoc A S B)
  have h₄ := (purified_liftLeft hx.1.right h.right F).trans (purified_dropL hx.1 h)
  rw [purified_symm (f x)] at h₄
  exact (hy F).trans (h₂.trans (add_le_add (h₁.trans (add_le_add h₃ hF)) h₄))

end Barrier

