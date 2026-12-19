import Barrier.PassMatrix
noncomputable section
open Matrix Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
open TwoD TwoD.B
namespace Barrier.Uniform
open Assembly
set_option linter.unusedSectionVars false
variable {A B E F Y Z I : Type} [Fintype A] [Fintype B] [Fintype E] [Fintype F]
  [Fintype Y] [Fintype Z] [Fintype I] [DecidableEq A] [DecidableEq B] [DecidableEq E]
  [DecidableEq F] [DecidableEq Y] [DecidableEq Z] [DecidableEq I]



variable {C D S : Type} [Fintype C] [Fintype D] [Fintype S] [DecidableEq C] [DecidableEq D] [DecidableEq S]

theorem pass_cmi (F : Channel B C) {ρ : Op (A × Y × B)} (h : State ρ) :
    cmi (pass F ρ) ≤ cmi ρ := by
  let V := dilation F
  have hv : Vᴴ * V = 1 := dilation_iso F
  let σ := extend (fun X => V * X * Vᴴ) (joinLeft ρ)
  have hs : State σ := h.joinLeft.extend_iso hv
  have he : leftTwo σ = joinLeft (pass F ρ) := by
    ext ⟨⟨a,s⟩,i⟩ ⟨⟨b,t⟩,j⟩
    exact congrArg (fun X => X i j) (dilation_act F (block (joinLeft ρ) (a,s) (b,t)))
  have hd : mi (regroup σ) = mi ρ := by
    let W := (1 : Op Y) ⊗ₖ V
    have hw : Wᴴ * W = 1 := withReference Y hv
    have hi : regroup σ = extend (fun X => W * X * Wᴴ) ρ := by
      ext ⟨a,s,z⟩ ⟨b,t,w⟩
      exact congrArg (fun X => X (s,z) (t,w)) (extend_iso V (block ρ a b))
    rw [hi,mi_iso hw h]
  have ht : State (regroup σ) := hs.relabel _
  have hm : thinRight (regroup σ) = pass F ρ := congrArg regroup he
  have hl : leftTwo (regroup σ) = leftTwo ρ := by
    ext ⟨a,s⟩ ⟨b,t⟩
    exact trace_iso hv (block (joinLeft ρ) (a,s) (b,t))
  rw [← hm]
  exact (cmi_thin_right ht).trans_eq (by rw [← chain,← chain ρ,hd,hl])

theorem pass_record (F : Channel B C) {ρ : Op (A × B)} {c : ℝ}
    (h : Recorded ρ c) : Recorded (extend F.act ρ) c := by
  obtain ⟨Y,i,j,σ,hs,he,hd,hc⟩ := h
  exact ⟨Y,i,j,pass F σ,pass_state F hs,(pass_ends F σ).trans (congrArg (extend F.act) he),
    pass_diagonal F hd,(pass_cmi F hs).trans hc⟩

theorem left_cmi (F : Channel A C) {ρ : Op (A × Y × B)} (h : State ρ) :
    cmi (liftLeft F ρ) ≤ cmi ρ := by
  have hh : State (flipCut ρ) := h.relabel _
  have he : flipCut (liftLeft F ρ) = pass F (flipCut ρ) := by
    ext ⟨b,y,a⟩ ⟨b',y',a'⟩
    rfl
  rw [← cmi_flip (h.liftLeft F),← cmi_flip h,he]
  exact pass_cmi F hh

end Barrier.Uniform

