import Barrier.PulseSlope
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

theorem response_left {M : SuperC S} (hm : Frozen M) {K ρ : Op (A × S)}
    (hk : K.IsHermitian) (hρ : State ρ) (z : ℂ) (hz : z.re = 0) :
    (response K ρ (amplify A M) z).re ≤ 1 := by
  have hu : (z/2).re = 0 := by simp [hz]
  have hv := flow_unitary hk.neg hu
  have hw := flow_unitary hk hu
  have hf := (unitary _).mul_mem (flow_unitary (log_herm ρ).neg hz) hv
  have hp := (unitary _).mul_mem ((unitary _).mul_mem hw (flow_unitary (log_herm ρ) hz)) hw
  rw [response,Complex.add_re,Complex.one_re]
  exact add_le_of_nonpos_right (generator_test hm hρ hf hp hv (pulse_cancel K ρ z))

theorem shifted {K ρ : Op S} (hk : K.IsHermitian) (hp : ρ.PosDef) (t : ℝ) :
    boltz (1/2) K * (pulse K ρ (edgePoint t))ᴴ * boltz (1/2) K =
      flow (-K) (edgePoint t/2) * ρ * flank K ρ (edgePoint t) := by
  let z := edgePoint t
  have he : conj z = 1 - z := eq_sub_iff_add_eq.mpr (edge_conj _)
  have hb : boltz (1/2) K = flow K (-(1/2)) := by
    rw [boltz,flow,← Complex.coe_smul]
    push_cast
    rfl
  have hl : flow K (-(1/2)) * flow K (conj (z/2)) = flow (-K) (z/2) := by
    rw [flow_neg,← flow_add,map_div₀,map_ofNat,he]
    congr 1
    ring
  have hr : flow K (conj (z/2)) * flow K (-(1/2)) = flow (-K) (z/2) := by
    rw [← flow_add,add_comm,flow_add,hl]
  have hm : mpow ρ (conj z) = ρ * flow (-QIT.mlog ρ) z := by
    rw [he,sub_eq_add_neg,mpow_add,mpow_one hp,flow_neg]
    rfl
  change boltz (1/2) K * (pulse K ρ z)ᴴ * boltz (1/2) K = _
  rw [pulse,conjTranspose_mul,conjTranspose_mul,flow_adj hk,mpow_adj,hb,← Matrix.mul_assoc,
    hl,Matrix.mul_assoc,Matrix.mul_assoc _ (flow K (conj _)) _,hr,hm]
  simp only [flank,z,Matrix.mul_assoc]

theorem response_middle {K ρ : Op S} (hk : K.IsHermitian) (hp : ρ.PosDef)
    (M : SuperC S) (t : ℝ) :
    1 - (response K ρ M (edgePoint t)).re =
      -(kms (boltz (1/2) K) (pulse K ρ (edgePoint t)) (M (pulse K ρ (edgePoint t)))).re := by
  rw [response,kms,shifted hk hp,Complex.add_re,Complex.one_re,
    Matrix.mul_assoc (flow _ _) ρ _,Matrix.mul_assoc (flow _ _) _ _,trace_mul_comm (flow _ _) _]
  simp only [Matrix.mul_assoc]
  ring


end Barrier.Production

