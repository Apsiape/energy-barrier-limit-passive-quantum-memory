import Barrier.ThirdCut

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


namespace RingRecord

variable {X P R W T Z : Type} [Fintype X] [Fintype P] [Fintype R] [Fintype W] [Fintype T]
  [Fintype Z] [DecidableEq X] [DecidableEq P] [DecidableEq R] [DecidableEq W]
  [DecidableEq T] [DecidableEq Z]


variable {ψ : Op (Doubled (X × P) R S W T F)}

/-- The three terms of the local cost. Only the second ring of the
primed copy is measured, and Q is shared by both terms involving Z. -/
def cost (Q : POVM S) (ψ : Op (Doubled (X × P) R S W T F)) : ℝ :=
  cmi (liveCut (liveCore (amsu ψ))) +
  cmi (residual (observe Q (ends (ends ψ)))) +
  cmi (revealed Q (thirdCut ψ))

theorem cost_bound (Q : POVM S) (h : State ψ) :
    cost Q ψ ≤ cmi (amsu ψ) + cmi (thirdCut ψ) + cmi (observe Q (ends (ends ψ))) := by
  obtain ⟨ha,hb⟩ := liveCore_bound h.amsu_state
  have hc := (liveCut_bound ha).trans hb
  have hd := residual_bound (h.outer.outer.observed Q)
  have he := revealed_bound Q (thirdCut_state h)
  rw [cost,add_right_comm]
  exact add_le_add (add_le_add hc he) hd

/-- Direct second-ring estimate before substituting the geometric size
bound. There is no dimension dependence on W,T or F. -/
theorem direct :
    ∃ K : ℝ, 0 < K ∧ ∀ (X P R S W T F : Type)
      [Fintype X] [Fintype P] [Fintype R] [Fintype S] [Fintype W] [Fintype T] [Fintype F]
      [DecidableEq X] [DecidableEq P] [DecidableEq R] [DecidableEq S]
      [DecidableEq W] [DecidableEq T] [DecidableEq F]
      (ψ : Op (Doubled (X × P) R S W T F)), Pure ψ →
      ∃ Q : POVM S, cost Q ψ ≤ cmi (amsu ψ) + cmi (thirdCut ψ) +
        K * recordSize (X × P) R S *
          (cmi (firstCut ψ) ^ (1/9 : ℝ) + cmi (amsu ψ) ^ (1/8 : ℝ)) := by
  obtain ⟨K,hK,h⟩ := two_cut_record
  refine ⟨K,hK,?_⟩
  intro X P R S W T F _ _ _ _ _ _ _ _ _ _ _ _ _ _ ψ hp
  obtain ⟨Q,hQ⟩ := h _ _ _ _ _ ψ hp
  exact ⟨Q,(cost_bound Q hp.1).trans (add_le_add le_rfl hQ)⟩

end RingRecord
end Barrier

