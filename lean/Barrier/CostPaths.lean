import Barrier.RingVector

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


open DoubleCut MeasureTheory


variable {ψ : Op (Doubled (X × P) R S W T F)}

def live (ψ : Op (Doubled (X × P) R S W T F)) := liveCut (liveCore (amsu ψ))
def remaining (Q : POVM S) (ψ : Op (Doubled (X × P) R S W T F)) :=
  residual (observe Q (ends (ends ψ)))
def extra (Q : POVM S) (ψ : Op (Doubled (X × P) R S W T F)) := revealed Q (thirdCut ψ)

theorem states (Q : POVM S) (h : State ψ) :
    State (live ψ) ∧ State (remaining Q ψ) ∧ State (extra Q ψ) := by
  refine ⟨?_,?_,?_⟩
  · exact (((liveCore_bound h.amsu_state).1.relabel
      (((Equiv.prodComm (P × R) X).trans (Equiv.prodAssoc X P R).symm).prodCongr
        ((Equiv.refl S).prodCongr (Equiv.prodAssoc W T F)))).moveLeft).moveRight
  · exact (((h.outer.outer.observed Q).relabel ((Equiv.refl (X × P)).prodCongr
      ((Equiv.refl _).prodCongr (exteriorEquiv W T F)))).thinLeft).thinRight
  · exact (((beforeRecord_bound (thirdCut_state h)).1.flipCut).answered Q).flipCut

theorem live_cont : Continuous (live (X := X) (P := P) (R := R) (S := S)
    (W := W) (T := T) (F := F)) := by
  apply continuous_matrix
  intro i j
  simp only [live,liveCut,liveCore,moveRight,moveLeft,thinRight,thinLeft,flipCut,
    localPerm,regroup,ends,amsu,submatrix_apply,of_apply]
  fun_prop

theorem remaining_cont (Q : POVM S) : Continuous (remaining (X := X) (P := P) (R := R)
    (W := W) (T := T) (F := F) Q) := by
  apply continuous_matrix
  intro i j
  simp only [remaining,residual,thinRight,thinLeft,flipCut,localPerm,regroup,
    ends,observe,submatrix_apply,of_apply]
  apply continuous_finsetSum
  intro _ _
  apply continuous_finsetSum
  intro _ _
  split <;> fun_prop

theorem extra_cont (Q : POVM S) : Continuous (extra (X := X) (P := P) (R := R)
    (W := W) (T := T) (F := F) Q) := by
  apply continuous_matrix
  intro i j
  simp only [extra,revealed,answered,beforeRecord,thirdCut,moveRight,moveLeft,thinRight,thinLeft,
    flipCut,localPerm,regroup,ends,observe,dropL,submatrix_apply,of_apply]
  split <;> fun_prop

theorem cost_nonneg (Q : POVM S) (h : State ψ) : 0 ≤ cost Q ψ := by
  obtain ⟨ha,hb,hc⟩ := states Q h
  exact add_nonneg (add_nonneg ha.cmi_nonneg hb.cmi_nonneg) hc.cmi_nonneg

theorem cost_cont (Q : POVM S) {ρ : Op (Live (X × P) R S W T F)} (h : State ρ) :
    Continuous (fun t => cost Q (vector ρ t)) := by
  have hv := vector_cont h
  have hs (t : ℝ) := states Q (vector_pure h t).1
  exact ((cmi_continuousOn.comp_continuous (live_cont.comp hv) (fun t => (hs t).1)).add
    (cmi_continuousOn.comp_continuous ((remaining_cont Q).comp hv) (fun t => (hs t).2.1))).add
      (cmi_continuousOn.comp_continuous ((extra_cont Q).comp hv) (fun t => (hs t).2.2))

end RingRecord
end Barrier

