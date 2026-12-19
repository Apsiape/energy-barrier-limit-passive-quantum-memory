import Barrier.PulseEdges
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

theorem herm_system (A : Type) [Fintype A] [DecidableEq A] (hk : K.IsHermitian) :
    (withSystem A K).IsHermitian := by
  unfold withSystem
  exact hk.isSelfAdjoint.map _

def loss (K : Op S) (M : SuperC S) (X : Op (A × S)) :=
  -(kms (boltz (1/2) (withSystem A K)) X (amplify A M X)).re

def cost (K : Op S) (M : SuperC S) (ρ : Op (A × S)) (y : ℝ) :=
  loss K M (pulse (withSystem A K) ρ (edgePoint y)) / Real.cosh (Real.pi*y)^2

/-- The pole subtraction gives a bound on the entire vertical line, without
a limit of semigroups inside the integral. -/
theorem pulse_budget {M : SuperC S} {ρ : Op (A × S)}
    (hk : K.IsHermitian) (hm : Frozen M) (hρ : State ρ) (hp : ρ.PosDef)
    (hs : ∀ X : Op (A × S), 0 ≤ loss K M X) :
    0 ≤ production K M ρ ∧ Integrable (cost K M ρ) ∧
    (∫ y, cost K M ρ y) ≤ 2 * (production K M ρ / Real.pi) := by
  let N := amplify A M
  let J := withSystem A K
  let f := response J ρ N
  have hj := herm_system A hk
  have hf := response_diff hj hρ N
  have h0 := response_zero (kills_one A hm) J ρ
  have hd := response_deriv hj hρ (kills_one A hm)
  have hb := response_bound hj hρ N
  have hl := response_left hm hj hρ
  have hr (t : ℝ) : 0 ≤ 1 - (f (edgePoint t)).re := by
    rw [show f = response J ρ N from rfl,response_middle hj hp]
    exact hs _
  obtain ⟨hn,hi⟩ := Strip.slope_sign hf h0 hd hb hl hr
  have hx : 0 ≤ production K M ρ := neg_nonneg.mpr hn
  have he : trace (ρ * N (QIT.mlog ρ + J)) = -(production K M ρ : ℂ) := by
    apply Complex.ext
    · rw [Complex.neg_re,Complex.ofReal_re,production,neg_neg]; rfl
    · rw [Complex.neg_im,Complex.ofReal_im,neg_zero]; exact hi
  have ht : HasDerivAt f (-(production K M ρ : ℂ)) 0 := he ▸ hd
  have hu := Strip.full_edge hf h0 ht hb hx hl hr
  refine ⟨hx,?_⟩
  simpa only [cost,loss,response_middle hj hp] using! hu


end Barrier.Production

