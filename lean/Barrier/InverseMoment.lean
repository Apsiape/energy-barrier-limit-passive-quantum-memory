import Barrier.ChannelSet
noncomputable section
open Matrix TwoD TwoD.B Set MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier.Nested
open Multi
open SquareTrace Schatten
set_option linter.unusedSectionVars false
variable {A B D : Type} [Fintype A] [Fintype B] [Fintype D]
  [DecidableEq A] [DecidableEq B] [DecidableEq D]
variable {ρ σ τ X Y T U V : Op A} {a b c u v s t p q r : ℝ}
variable {f g : ℝ → Op A}

open Block Propagation
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
variable {H η ξ : Alg d} {B₀ : Block.Circuit d} {m : ℝ} {k : ℕ}

open Thermal Thermal.Visible
open scoped ComplexConjugate
variable {I : Type} [Fintype I] {P Q R : Finset S} {z : ℂ}
variable {J K : I → Alg d} {W G L M N : Alg d}

open Example
variable {Φ Ψ : ChannelSpace d}

theorem feasible_pd (hΦ : Φ ∈ feasible d P Q) (hw : W.PosDef) : (Φ W).PosDef := by
  obtain ⟨I,hI,K,hk,rfl⟩ := to_channel hΦ
  have he := log_floor hw (le_refl _)
  have hl : 0 ≤ adjoint K (W - Real.exp (-‖QIT.mlog W‖) • (1:Alg d)) := by
    rw [adjoint_apply,Block.dual]
    exact Finset.sum_nonneg fun _ _ =>
      ((sub_nonneg.mpr he).posSemidef.conjTranspose_mul_mul_same _).nonneg
  rw [map_sub,map_smul,show adjoint K 1 = 1 from hΦ.1.2] at hl
  exact ((IsStrictlyPositive.smul (Real.exp_pos _) (isStrictlyPositive_one (A := Alg d))).of_le
    (sub_nonneg.mp hl)).posDef

theorem cost_pos (hw : W.PosDef) (H : Alg d) (hm : 0 < m) : 0 < cost H W m := by
  have := config_ne d
  exact (norm_pos_iff.mpr (test_pd hw H _).inv.isUnit.ne_zero).trans_le (op_le_sn hm _)

theorem cost_cont (H : Alg d) (hw : W.PosDef) (hm : 1 < m) (P Q : Finset S) :
    ContinuousOn (fun Φ => cost H (Φ W) m) (feasible d P Q) := by
  intro Φ hΦ
  have ht : Continuous (fun Ψ : ChannelSpace d => test H (Ψ W) (1/(2*m))) := by
    unfold test
    fun_prop
  have hi := (differentiableAt_inverse (𝕜 := ℝ)
    (test_pd (feasible_pd hΦ hw) H (1/(2*m))).isUnit).continuousAt
  simp only [cost,nonsing_inv_eq_ringInverse]
  have h₀ : ContinuousAt (fun Ψ : ChannelSpace d =>
      Ring.inverse (test H (Ψ W) (1/(2*m)))) Φ :=
    hi.comp (f := fun Ψ : ChannelSpace d => test H (Ψ W) (1/(2*m))) ht.continuousAt
  exact ((sn_cont hm).continuousAt.comp h₀).continuousWithinAt

end Barrier.Nested


