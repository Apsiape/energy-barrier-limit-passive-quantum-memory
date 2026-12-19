import Barrier.LiftOrder

noncomputable section
open Matrix TwoD Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]

open scoped ComplexConjugate
variable {ρ : Op (A × S × B)}

theorem State.full_marginals (h : State ρ) (hp : ρ.PosDef) :
    (leftTwo ρ).PosDef ∧ (dropL ρ).PosDef ∧ (dropR (dropL ρ)).PosDef := by
  have := h.left.inhabited
  have := h.right.right.inhabited
  exact ⟨QIT.ptrR_posDef (QIT.posDef_submatrix_equiv' hp _),QIT.ptrL_posDef hp,
    QIT.ptrR_posDef (QIT.ptrL_posDef hp)⟩

theorem trace_three_gram (X T Y : Op A) :
    trace ((X * T * Y)ᴴ * (X * T * Y)) = trace (Xᴴ * X * T * (Y * Yᴴ) * Tᴴ) := by
  rw [conjTranspose_mul,conjTranspose_mul,← Matrix.mul_assoc Yᴴ,Matrix.mul_assoc (Yᴴ * Tᴴ),
    trace_mul_comm (Yᴴ * Tᴴ)]
  simp only [Matrix.mul_assoc]

theorem gram_order (X : Op (S × B)) (T : Op S) (Y : Op (A × S)) :
    hsSq (onSB A X * onS A B T * onAS B Y) =
      (trace (dropL (Y * Yᴴ) * (Tᴴ * dropR (Xᴴ * X) * T))).re := by
  rw [hsSq,trace_three_gram,adj_map,adj_map,adj_map,← map_mul,← map_mul,trace_overlap]

def forwardOrder (ρ : Op (A × S × B)) (t : ℝ) :=
  onSB A (mpow (dropL ρ) (edgePoint t)) *
    onS A B (mpow (dropR (dropL ρ)) (-edgePoint t)) *
    onAS B (mpow (leftTwo ρ) (edgePoint t))

def backwardOrder (ρ : Op (A × S × B)) (t : ℝ) :=
  onAS B (mpow (leftTwo ρ) (edgePoint t)) *
    onS A B (mpow (dropR (dropL ρ)) (-edgePoint t)) *
    onSB A (mpow (dropL ρ) (edgePoint t))

theorem edge_flip (t : ℝ) : conj (edgePoint t) = edgePoint (-t) := by
  apply Complex.ext <;> simp [edgePoint]

theorem forward_norm (h : State ρ) (hp : ρ.PosDef) (t : ℝ) :
    hsSq (forwardOrder ρ t) = 1 := by
  obtain ⟨ha,hb,hs⟩ := h.full_marginals hp
  have he : (mpow (dropR (dropL ρ)) (-edgePoint t))ᴴ * dropR (dropL ρ) *
      mpow (dropR (dropL ρ)) (-edgePoint t) = 1 := by
    have hx := mpow_cancel hs (-t)
    rw [mpow_adj,map_neg,edge_flip,neg_neg] at hx
    rw [mpow_adj,map_neg,edge_flip]
    exact hx
  rw [forwardOrder, gram_order,mpow_gram hb,mpow_gram' ha,he,Matrix.mul_one,
    h.pair.right.2,Complex.one_re]

theorem backward_norm (h : State ρ) (hp : ρ.PosDef) (t : ℝ) :
    hsSq (backwardOrder ρ t) = 1 := by
  have he : backwardOrder ρ t = (forwardOrder ρ (-t))ᴴ := by
    simp only [forwardOrder,backwardOrder,conjTranspose_mul,adj_map,mpow_adj,map_neg,
      edge_flip,neg_neg,Matrix.mul_assoc]
  rw [he,hsSq,conjTranspose_conjTranspose,trace_mul_comm]
  exact forward_norm h hp _

def logAS (ρ : Op (A × S × B)) := onAS B (QIT.mlog (leftTwo ρ))
def logSB (ρ : Op (A × S × B)) := onSB A (QIT.mlog (dropL ρ))
def minusLogS (ρ : Op (A × S × B)) := -onS A B (QIT.mlog (dropR (dropL ρ)))

theorem forward_flow (ρ : Op (A × S × B)) (t : ℝ) :
    flow (logSB ρ) (edgePoint t) * flow (minusLogS ρ) (edgePoint t) *
      flow (logAS ρ) (edgePoint t) = forwardOrder ρ t := by
  rw [logSB,logAS,minusLogS,flow_neg,flow_map,flow_map,flow_map]
  rfl

theorem backward_flow (ρ : Op (A × S × B)) (t : ℝ) :
    flow (logAS ρ) (edgePoint t) * flow (minusLogS ρ) (edgePoint t) *
      flow (logSB ρ) (edgePoint t) = backwardOrder ρ t := by
  rw [logSB,logAS,minusLogS,flow_neg,flow_map,flow_map,flow_map]
  rfl

theorem order_slope (h : State ρ) :
    trace (ρ * (-QIT.mlog ρ + (logSB ρ + minusLogS ρ + logAS ρ))) = -(cmi ρ : ℂ) := by
  simp only [logSB,minusLogS,logAS,Matrix.mul_add,Matrix.mul_neg,trace_add,trace_neg,
    trace_onSB,trace_onAS,trace_onS,entropy_trace h,entropy_trace h.right,
    entropy_trace h.pair,entropy_trace h.right.left,cmi,Complex.ofReal_sub,Complex.ofReal_add]
  ring

theorem forward_trace (h : State ρ) (hp : ρ.PosDef) :
    OrderTrace (fun t => mpow ρ (edgePoint t)) (forwardOrder ρ) (cmi ρ)
      (orderFn ρ (logSB ρ) (minusLogS ρ) (logAS ρ)) := by
  have H : (logAS ρ).IsHermitian := (log_herm _).isSelfAdjoint.map (onAS B)
  have G : (logSB ρ).IsHermitian := (log_herm _).isSelfAdjoint.map (onSB A)
  have I : (minusLogS ρ).IsHermitian := ((log_herm _).isSelfAdjoint.map (onS A B)).neg
  have ho := order_trace h hp G I H (order_slope h) (fun t => by
    rw [forward_flow,forward_norm h hp])
  simp only [forward_flow] at ho
  exact ho

theorem backward_trace (h : State ρ) (hp : ρ.PosDef) :
    OrderTrace (fun t => mpow ρ (edgePoint t)) (backwardOrder ρ) (cmi ρ)
      (orderFn ρ (logAS ρ) (minusLogS ρ) (logSB ρ)) := by
  have H : (logAS ρ).IsHermitian := (log_herm _).isSelfAdjoint.map (onAS B)
  have G : (logSB ρ).IsHermitian := (log_herm _).isSelfAdjoint.map (onSB A)
  have I : (minusLogS ρ).IsHermitian := ((log_herm _).isSelfAdjoint.map (onS A B)).neg
  have he : logAS ρ + minusLogS ρ + logSB ρ = logSB ρ + minusLogS ρ + logAS ρ := by
    rw [add_comm _ (logSB ρ),add_comm (logAS ρ),add_assoc]
  have ho := order_trace h hp H I G (x := cmi ρ) (by rw [he,order_slope h]) (fun t => by
    rw [backward_flow,backward_norm h hp])
  simp only [backward_flow] at ho
  exact ho

/-- The common-parameter conclusion of the two ordered products lemma. -/
theorem two_orders (h : State ρ) (hp : ρ.PosDef) :
    ∃ t ∈ Icc (-1:ℝ) 1,
      hs (mpow ρ (edgePoint t) - forwardOrder ρ t) ≤ 2 * Real.sqrt (cmi ρ) ∧
      hs (mpow ρ (edgePoint t) - backwardOrder ρ t) ≤ 2 * Real.sqrt (cmi ρ) :=
  simultaneous_orders (forward_trace h hp) (backward_trace h hp) (mpow_unit h hp)

end Barrier


