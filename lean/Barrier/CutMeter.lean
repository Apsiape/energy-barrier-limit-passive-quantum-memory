import Barrier.TwoCuts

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


/-- Move the classical answer from the middle to the last register. -/
def answered (P : POVM E) (ρ : Op (A × S × E)) : Op (A × S × Fin P.count) :=
  localPerm (observe P ρ) (Equiv.refl A) (Equiv.prodComm S (Fin P.count))

theorem State.answered {ρ : Op (A × S × E)} (h : State ρ) (P : POVM E) :
    State (Barrier.answered P ρ) := (h.observed P).relabel _

theorem cmi_answered (P : POVM E) {ρ : Op (A × S × E)} (h : State ρ) :
    cmi (answered P ρ) ≤ cmi ρ := by
  obtain ⟨V,hv,hr⟩ := P.meter_exists
  let σ := extend (fun X => V * X * Vᴴ) (joinLeft ρ)
  have hs : State σ := h.joinLeft.extend_iso hv
  have he : leftTwo σ = joinLeft (answered P ρ) := by
    ext ⟨⟨a,s⟩,i⟩ ⟨⟨b,t⟩,j⟩
    change dropR (V * block (joinLeft ρ) (a,s) (b,t) * Vᴴ) i j =
      observe P ρ (a,i,s) (b,j,t)
    rw [hr,observe_entry]
    rfl
  have hh : leftTwo (answered P ρ) = leftTwo ρ := observe_forget P ρ
  have hd : mi (regroup σ) = mi ρ := by
    let W := (1 : Op S) ⊗ₖ V
    have hw : Wᴴ * W = 1 := withReference S hv
    have hi : regroup σ = extend (fun X => W * X * Wᴴ) ρ := by
      ext ⟨a,s,z⟩ ⟨b,t,w⟩
      exact congrArg (fun X => X (s,z) (t,w)) (extend_iso V (block ρ a b))
    rw [hi,mi_iso hw h]
  have ht : State (regroup σ) := hs.relabel _
  have hm : thinRight (regroup σ) = answered P ρ :=
    congrArg regroup he
  calc
    _ = cmi (thinRight (regroup σ)) := by rw [hm]
    _ ≤ cmi (regroup σ) := cmi_thin_right ht
    _ = cmi ρ := by
      have hl : leftTwo (regroup σ) = leftTwo ρ := by
        rw [← hh,← hm]
        ext a b
        simp [leftTwo,thinRight,flipCut,flipCutEquiv,regroup,thinLeft,ends,dropR,
          Fintype.sum_prod_type]
      rw [← chain,← chain ρ,hd,hl]

end Barrier

