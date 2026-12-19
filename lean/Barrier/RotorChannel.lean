import Barrier.ClosedRotor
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

def conjugate (U : Op S) (X : Op S) := U * X * Uᴴ

theorem rotated {ρ : Op (A × S)} (h : State ρ) (hu : U ∈ unitary (Op S)) :
    State (extend (conjugate U) ρ) := h.extend_iso hu.1

def undo (F : Channel S S) (U : Op S) (hu : U ∈ unitary (Op S)) : Channel S S where
  count := F.count
  K i := F.K i * Uᴴ
  tp := by
    simp only [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
    simp_rw [← Matrix.mul_assoc (F.K _)ᴴ (F.K _)]
    rw [← Matrix.mul_sum,← Matrix.sum_mul,F.tp,Matrix.one_mul]
    exact hu.2

theorem undo_act (F : Channel S S) (hu : U ∈ unitary (Op S)) (X : Op S) :
    (undo F U hu).act (conjugate U X) = F.act X := by
  have he : Uᴴ * U = 1 := hu.1
  unfold Channel.act
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [undo,conjugate,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
  simp only [← Matrix.mul_assoc Uᴴ U,he,Matrix.one_mul]

def snapshot (P : Propagator S) (ρ : Op (A × S)) (t : ℝ) (U : Op S) :=
  extend (conjugate U) (extend (P t 0) ρ)

theorem snapshot_state {ρ : Op (A × S)} (h : State ρ)
    (hc : CPTP (P t 0)) (hu : U ∈ unitary (Op S)) :
    State (snapshot P ρ t U) := by
  apply rotated _ hu
  obtain ⟨F,hf⟩ := hc
  rw [show ⇑(P t 0) = F.act from funext hf]
  exact h.channel F

theorem resume (ρ : Op (A × S)) (hc : CPTP (P T t))
    (hp : P T 0 = P T t * P t 0) (hu : U ∈ unitary (Op S)) :
    ∃ F : Channel S S, extend F.act (snapshot P ρ t U) = extend (P T 0) ρ := by
  obtain ⟨F,hf⟩ := hc
  refine ⟨undo F U hu,?_⟩
  rw [hp]
  ext ⟨a,x⟩ ⟨b,y⟩
  have hh := (undo_act F hu (P t 0 (block ρ a b))).trans (hf _).symm
  exact congrArg (fun X => X x y) hh

end Barrier.Production

