import Barrier.FrozenSlope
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

variable {ρ : Op S} {M : SuperC S}

/-- Symmetric insertion of the unnormalized Gibbs factors. -/
def pulse (K ρ : Op S) (z : ℂ) :=
  flow K (z/2) * mpow ρ z * flow K (z/2)

def flank (K ρ : Op S) (z : ℂ) := flow (-QIT.mlog ρ) z * flow (-K) (z/2)

def response (K ρ : Op S) (M : SuperC S) (z : ℂ) :=
  1 + trace (ρ * (flank K ρ z * M (pulse K ρ z) * flow (-K) (z/2)))

theorem half_flow (K : Op S) (z : ℂ) :
    flow K (z/2) = flow ((1/2:ℝ) • K) z := by
  rw [flow,flow,← Complex.coe_smul,smul_smul]
  congr 2
  push_cast
  ring

theorem strip_half [Nonempty S] (hk : K.IsHermitian) :
    StripFlow (fun z => flow K (z/2)) ((1/2:ℝ) • K) := by
  simp_rw [half_flow]
  exact flow_strip (hk.smul (by simp [IsSelfAdjoint]))

theorem strip_pulse [Nonempty S] (hk : K.IsHermitian) (ρ : Op S) :
    StripFlow (pulse K ρ) (QIT.mlog ρ + K) := by
  have he : (1/2:ℝ) • K + QIT.mlog ρ + (1/2:ℝ) • K = QIT.mlog ρ + K := by
    rw [add_comm _ (QIT.mlog ρ),add_assoc,← add_smul]
    norm_num
  rw [← he]
  exact ((strip_half hk).mul (flow_strip (log_herm ρ))).mul (strip_half hk)

theorem strip_flank [Nonempty S] (hk : K.IsHermitian) (ρ : Op S) :
    StripFlow (flank K ρ) (-QIT.mlog ρ + (1/2:ℝ) • (-K)) :=
  (flow_strip (log_herm ρ).neg).mul (strip_half hk.neg)

theorem pulse_cancel (K ρ : Op S) (z : ℂ) :
    flank K ρ z * pulse K ρ z * flow (-K) (z/2) = 1 := by
  have h₁ : flow (-K) (z/2) * flow K (z/2) = 1 := by
    rw [flow_neg,← flow_add,neg_add_cancel,flow_zero]
  have h₂ : flow K (z/2) * flow (-K) (z/2) = 1 := by
    rw [flow_neg,← flow_add,add_neg_cancel,flow_zero]
  rw [flank,pulse,Matrix.mul_assoc _ _ (flow (-K) _),Matrix.mul_assoc _ (flow K _) _,h₂,Matrix.mul_one,
    ← Matrix.mul_assoc,Matrix.mul_assoc _ (flow (-K) _) _,h₁,Matrix.mul_one,
    mpow,flow_neg,← flow_add,neg_add_cancel,flow_zero]


end Barrier.Production

