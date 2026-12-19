import Barrier.LossStep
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

theorem ratio_exp (hm : 0 < m) :
    m/(m+1) ≤ Real.exp (-(m+1)⁻¹) := by
  have h := Real.add_one_le_exp (-(m+1)⁻¹)
  apply le_trans _ h
  field_simp
  linarith

theorem recurrence {y : ℕ → ℝ} (hm : 0 < m) (j : ℕ)
    (hend : y j ≤ b) (h : ∀ i < j, y i ≤ 17 + m*(y (i+1)-y i)) :
    y 0 ≤ 17 + (m/(m+1))^j * b := by
  induction j generalizing y with
  | zero => simp only [pow_zero,one_mul]; linarith
  | succ j ih =>
    have hu := ih (y := fun i => y (i+1)) hend (fun i hi => h _ (Nat.succ_lt_succ hi))
    have ht := h 0 (Nat.succ_pos j)
    have hr : y 0 - 17 ≤ m/(m+1) * (y 1-17) := by
      rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < m+1)]
      linarith
    rw [pow_succ',mul_assoc]
    exact sub_le_iff_le_add'.mp (hr.trans (mul_le_mul_of_nonneg_left
      (sub_le_iff_le_add'.mpr hu) (by positivity)))

theorem uniform_loss {y : ℕ → ℝ} (hm : 0 < m) (j : ℕ) (hb : 0 < b)
    (hw : (m+1)*Real.log b ≤ j)
    (hend : y j ≤ b) (h : ∀ i < j, y i ≤ 17 + m*(y (i+1)-y i)) :
    y 0 ≤ 18 := by
  apply (recurrence hm j hend h).trans
  have ht := pow_le_pow_left₀ (by positivity) (ratio_exp hm) j
  rw [← Real.exp_nat_mul] at ht
  have he : Real.exp ((j:ℝ) * -(m+1)⁻¹) ≤ b⁻¹ := by
    rw [← Real.le_log_iff_exp_le (inv_pos.mpr hb),Real.log_inv,mul_neg,neg_le_neg_iff,
      ← div_eq_mul_inv,le_div_iff₀ (by positivity : 0 < m+1),mul_comm]
    exact hw
  have hv := mul_le_mul_of_nonneg_right (ht.trans he) hb.le
  rw [inv_mul_cancel₀ hb.ne'] at hv
  linarith

end Barrier.Nested


