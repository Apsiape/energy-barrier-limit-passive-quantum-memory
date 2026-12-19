import Barrier.EndpointAverage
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

theorem flow_size (hh : H.IsHermitian) (s : ℝ) :
    ‖flow H s‖ ≤ Real.exp (|s| * ‖H‖) := by
  have he := herm_exp_bound (hh.smul (show IsSelfAdjoint (s:ℂ) by simp [IsSelfAdjoint]))
  rwa [norm_smul,Complex.norm_real,Real.norm_eq_abs] at he

theorem test_inverse (hh : H.IsHermitian) (hw : W.PosDef) (s : ℝ) :
    (test H W s)⁻¹ = flow H s * W⁻¹ * flow H s := by
  apply Matrix.inv_eq_right_inv
  rw [test,flow_adj hh,map_neg,Complex.conj_ofReal]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (flow H (-(s:ℂ))) (flow H s),flow_cancel',Matrix.one_mul,
    ← Matrix.mul_assoc W,inv_r hw.isUnit,Matrix.one_mul,flow_cancel']

theorem inverse_back (hh : H.IsHermitian) (hw : W.PosDef) (s : ℝ) :
    W⁻¹ = flow H (-(s:ℂ)) * (test H W s)⁻¹ * flow H (-(s:ℂ)) := by
  rw [test_inverse hh hw]
  exact (sandwich_back (flow_cancel H s) (flow_cancel' H s) W⁻¹).symm

theorem cost_lower (hh : H.IsHermitian) (hw : W.PosDef) (hm : 1 < m) :
    sn m W⁻¹ ≤ Real.exp (2*(1/(2*m))*‖H‖) * cost H W m := by
  have hp := zero_lt_one.trans hm
  let s := 1/(2*m)
  have hs : 0 < s := by unfold s; positivity
  have ht := flow_size hh (-s)
  rw [Complex.ofReal_neg,abs_neg,abs_of_pos hs] at ht
  rw [inverse_back hh hw s]
  apply (sn_sandwich hm _ _ ht).trans_eq
  rw [exp_square,← mul_assoc]
  rfl

theorem cost_upper (hh : H.IsHermitian) (hw : W.PosDef) (hm : 1 < m) :
    cost H W m ≤ Real.exp (2*(1/(2*m))*‖H‖) * sn m W⁻¹ := by
  have hp := zero_lt_one.trans hm
  let s := 1/(2*m)
  have hs : 0 < s := by unfold s; positivity
  have ht := flow_size hh s
  rw [abs_of_pos hs] at ht
  rw [cost,test_inverse hh hw]
  apply (sn_sandwich hm _ _ ht).trans_eq
  rw [exp_square,← mul_assoc]

theorem endpoint (ho : Optimal P Q H W k Φ) (hr : P ⊆ Q) (hh : H.IsHermitian)
    (hw : W.PosDef) (hk : 1 < k) :
    cost H (Φ W) k ≤ Real.exp (4*(1/(2*(k:ℝ)))*‖H‖) * cost H W k := by
  obtain ⟨I,hI,K,he⟩ := eraser d Q
  apply (ho.minimal _ (eraser_mem he hr)).trans
  have ht : adjoint K W = averageOut Q W := (adjoint_apply K W).trans (he.action W)
  have hk' : 1 < (k:ℝ) := by exact_mod_cast hk
  rw [ht]
  apply (cost_upper hh (avg_positive Q hw) hk').trans
  apply (mul_le_mul_of_nonneg_left ((average_inverse hw hk Q).trans
    (cost_lower hh hw hk')) (Real.exp_pos _).le).trans_eq
  rw [← mul_assoc,← Real.exp_add]
  congr 2
  ring

end Barrier.Nested


