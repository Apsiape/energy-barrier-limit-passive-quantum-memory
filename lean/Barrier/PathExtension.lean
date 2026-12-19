import Barrier.BulkBudget
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder ComplexConjugate
open TwoD TwoD.B
namespace Barrier.Production
open Schatten
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]
  {K H U : Op S} {β t u v T : ℝ} {P : Propagator S} {L : ℝ → SuperC S}

/-- Blockwise action of the system superoperator on a fixed joint input. -/
def atInput (ρ : Op (A × S)) : SuperC S →L[ℂ] Op (A × S) :=
  LinearMap.toContinuousLinearMap {
    toFun M := extend M ρ
    map_add' := fun M N => by ext; rfl
    map_smul' := fun c M => by ext; rfl }

theorem eval_ac {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (M : (E →L[ℂ] E) →L[ℂ] F)
    {g : ℝ → E →L[ℂ] E} (h : AbsolutelyContinuousOnInterval g u v) :
    AbsolutelyContinuousOnInterval (fun t => M (g t)) u v :=
  M.lipschitzWith.comp_absolutelyContinuousOnInterval h

theorem eval_deriv {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
    (M : (E →L[ℂ] E) →L[ℂ] F) {g : ℝ → E →L[ℂ] E} {D : E →L[ℂ] E}
    (hd : HasDerivAt g D t) : HasDerivAt (fun s => M (g s)) (M D) t :=
  (M.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt _ hd

def path (P : Propagator S) (ρ : Op (A × S)) (t : ℝ) := extend (P t 0) ρ

theorem path_ac (hP : Evolves (fun t => L t) P) (hT : 0 ≤ T) (ρ : Op (A × S)) :
    AbsolutelyContinuousOnInterval (path P ρ) 0 T :=
  eval_ac (atInput ρ) (hP.forwardAC 0 T le_rfl hT)

theorem path_deriv {D : SuperC S} (ρ : Op (A × S))
    (hd : HasDerivAt (fun s => P s 0) (D * P t 0) t) :
    HasDerivAt (path P ρ) (extend D (path P ρ t)) t :=
  eval_deriv (atInput ρ) hd

theorem path_state {ρ : Op (A × S)} (h : State ρ) (hc : CPTP (P t 0)) :
    State (path P ρ t) := by
  obtain ⟨F,hf⟩ := hc
  unfold path
  rw [show ⇑(P t 0) = F.act from funext hf]
  exact h.channel F

end Barrier.Production

