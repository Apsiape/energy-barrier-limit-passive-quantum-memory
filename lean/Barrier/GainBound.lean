import Barrier.GainControl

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

theorem contribution_state {X : Op (A × B)} (h : State X) : contribution X = mi X := by
  simp [contribution,mi,h.2]

theorem contribution_gain (A : Type) [Fintype A] [DecidableEq A] {P : POVM E}
    (hp : Informative P) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ X : Op (A × E), X.PosSemidef →
      contribution X ≤ ε * mass X + K * purityGain P X := by
  obtain ⟨K,hK,hh⟩ := mi_from_gain A hp hε
  refine ⟨K,hK,fun X hx => ?_⟩
  rcases mass_pos_or_zero hx with h|hz
  · have hs := unscale_state hx h
    have he := hh _ hs
    rw [← contribution_state hs,contribution_smul hx,gain_scale,mul_left_comm K] at he
    have hv := mul_le_mul_of_nonneg_left he h.le
    rw [mul_inv_cancel_left₀ h.ne',mul_add,mul_inv_cancel_left₀ h.ne',mul_comm _ ε] at hv
    exact hv
  · subst X
    have hz : purityGain P (0 : Op (A × E)) = 0 := by
      simpa using gain_scale P (0 : Op (A × E)) 0
    simp [contribution_null,hz,mass]

end Barrier


