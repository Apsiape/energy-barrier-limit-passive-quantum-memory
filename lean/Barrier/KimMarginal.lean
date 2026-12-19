import Barrier.KimStrip

noncomputable section
open Matrix TwoD Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]

open scoped ComplexConjugate
open SquareTrace
namespace Kim
variable {ρ : Op (A × S × B)}


def combined (ρ : Op (A × S × B)) (z : ℂ) :=
  flow (logSB ρ) z * flow (minusLogS ρ) z * flow (logAS ρ) z

theorem combined_eq (ρ : Op (A × S × B)) (z : ℂ) :
    combined ρ z = onSB A (mpow (dropL ρ) z) *
      onS A B (mpow (dropR (dropL ρ)) (-z)) * onAS B (mpow (leftTwo ρ) z) := by
  rw [combined,logSB,minusLogS,logAS,flow_neg,flow_map,flow_map,flow_map]
  rfl

theorem tr_overlap (X : Op (S × B)) (T : Op S) (Y : Op (A × S)) :
    trace (onSB A X * onS A B T * onAS B Y) =
      trace (dropL Y * (dropR X * T)) := by
  simpa using trace_overlap X T (1 : Op S) Y

theorem left_marginal (h : State ρ) (hp : ρ.PosDef) (L : Op (A × S)) :
    trace (combined ρ 1 * onAS B L) = trace (ρ * onAS B L) := by
  obtain ⟨ha,hb,hs⟩ := h.full_marginals hp
  have he := mpow_inv (dropR (dropL ρ)) (-1)
  rw [neg_neg,mpow_one hs] at he
  rw [combined_eq,mpow_one ha,mpow_one hb,Matrix.mul_assoc _ (onAS B _),
    ← map_mul,tr_overlap,he,Matrix.mul_one,trace_onAS]
  exact QIT.trace_ptrL _

theorem right_marginal (h : State ρ) (hp : ρ.PosDef) (R : Op (S × B)) :
    trace (combined ρ 1 * onSB A R) = trace (ρ * onSB A R) := by
  obtain ⟨ha,hb,hs⟩ := h.full_marginals hp
  have he := mpow_inv (dropR (dropL ρ)) 1
  rw [mpow_one hs] at he
  rw [combined_eq,mpow_one ha,mpow_one hb,trace_mul_comm _ (onSB A R),
    ← Matrix.mul_assoc,← Matrix.mul_assoc,← map_mul,tr_overlap,
    show dropL (leftTwo ρ) = dropR (dropL ρ) from QIT.ptrL_margAB ρ,
    ← Matrix.mul_assoc,trace_mul_comm,← Matrix.mul_assoc,he,Matrix.one_mul,trace_onSB,
    trace_mul_comm (dropL ρ)]
  exact QIT.trace_ptrR _

theorem middle_insertion (h : State ρ) (hp : ρ.PosDef) (T : Op S) :
    trace (flow (logSB ρ) 1 * flow (minusLogS ρ) 1 * onS A B T * flow (logAS ρ) 1) =
      trace (ρ * onS A B T) := by
  obtain ⟨ha,hb,hs⟩ := h.full_marginals hp
  have he := mpow_inv (dropR (dropL ρ)) (-1)
  rw [neg_neg,mpow_one hs] at he
  rw [logSB,minusLogS,logAS,flow_neg,flow_map,flow_map,flow_map]
  change trace (onSB A (mpow (dropL ρ) 1) * onS A B (mpow (dropR (dropL ρ)) (-1)) *
      onS A B T * onAS B (mpow (leftTwo ρ) 1)) = _
  rw [mpow_one ha,mpow_one hb,Matrix.mul_assoc _ (onS A B _) (onS A B T),← map_mul,tr_overlap,
    ← Matrix.mul_assoc (dropR (dropL ρ)),he,Matrix.one_mul,
    show dropL (leftTwo ρ) = dropR (dropL ρ) from QIT.ptrL_margAB ρ,trace_onS]

end Kim
end Barrier

