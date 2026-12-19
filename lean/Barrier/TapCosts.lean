import Barrier.TapLive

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


namespace Assembly.Tap
open RingRecord

variable {X P R W T Z : Type} [Fintype X] [Fintype P] [Fintype R] [Fintype W] [Fintype T]
  [Fintype Z] [DecidableEq X] [DecidableEq P] [DecidableEq R] [DecidableEq W]
  [DecidableEq T] [DecidableEq Z]


open DoubleCut MeasureTheory



/-- All other answers are obtained by one POVM on F′. -/
theorem paired_costs (Q : POVM S) (V : Table F Z)
    {ψ : Op (Doubled (X × P) R S W T F)} (h : State ψ) :
    cmi (trim (V.keep (extra Q ψ))) + cmi (V.keep (extra Q ψ)) ≤ RingRecord.cost Q ψ := by
  obtain ⟨hl,hr,he⟩ := states Q h
  rw [keep_trim,trim_extra]
  have hc : RingRecord.cost Q ψ =
      cmi (RingRecord.live ψ) + cmi (RingRecord.remaining Q ψ) + cmi (extra Q ψ) := rfl
  rw [hc]
  exact add_le_add ((V.keep_le hr).trans (le_add_of_nonneg_left hl.cmi_nonneg)) (V.keep_le he)

theorem only_live (Q : POVM S)
    {ψ : Op (Doubled (X × P) R S W T F)} (h : State ψ) :
    cmi (RingRecord.live ψ) ≤ RingRecord.cost Q ψ := by
  obtain ⟨_,hr,he⟩ := states Q h
  exact (le_add_of_nonneg_right hr.cmi_nonneg).trans (le_add_of_nonneg_right he.cmi_nonneg)

end Assembly.Tap
end Barrier


