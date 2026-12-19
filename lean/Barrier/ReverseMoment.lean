import Barrier.BudgetConclusion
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

theorem half_factor [Nonempty A] (hy : Y.PosDef) :
    CFC.sqrt Y * mpow Y (-(1/2:ℂ)) = 1 ∧
    mpow Y (-(1/2:ℂ)) = CFC.sqrt Y⁻¹ := by
  have ha : CFC.sqrt Y = mpow Y (1/2) := by
    rw [sqrt_power hy.posSemidef,pp_flow hy,mpow]
    push_cast
    rfl
  rw [ha]
  constructor
  · rw [← mpow_add,add_neg_cancel,mpow,flow_zero]
  have hb : Y⁻¹ = mpow Y (-1) := by
    apply Matrix.inv_eq_right_inv
    nth_rw 1 [← mpow_one hy]
    rw [← mpow_add,add_neg_cancel,mpow,flow_zero]
  have ht : 0 ≤ mpow Y (-(1/2:ℂ)) := by
    have he : mpow Y (-(1/2:ℂ)) = positivePower Y (-(1/2)) := by
      rw [pp_flow hy,mpow]; push_cast; rfl
    rw [he]
    exact cfc_nonneg fun _ hx => Real.rpow_nonneg
      (spectrum_nonneg_of_nonneg hy.posSemidef.nonneg hx) _
  rw [hb,show mpow Y (-1) = mpow Y (-(1/2:ℂ))*mpow Y (-(1/2:ℂ)) by
    rw [← mpow_add,show -(1/2:ℂ) + -(1/2:ℂ) = -1 by ring],CFC.sqrt_mul_self _ ht]

theorem gram_pair (hx : X.PosSemidef) (hy : Y.PosSemidef) :
    sn 2 (CFC.sqrt X * CFC.sqrt Y)^2 = (trace (X*Y)).re := by
  have ht := gram_even (X := CFC.sqrt X * CFC.sqrt Y) (m := 1) (by decide)
  rw [Nat.cast_one,mul_one,Real.rpow_two,pow_one,conjTranspose_mul,
    sqrt_adj,sqrt_adj,← Matrix.mul_assoc,Matrix.mul_assoc (CFC.sqrt Y) (CFC.sqrt X) (CFC.sqrt X),
    CFC.sqrt_mul_sqrt_self _ hx.nonneg,Matrix.mul_assoc,trace_mul_comm,
    Matrix.mul_assoc,CFC.sqrt_mul_sqrt_self _ hy.nonneg] at ht
  exact ht.symm

/-- The reverse Hölder direction used to compare a channel and its adjoint. -/
theorem reverse_holder [Nonempty A] (hx : X.PosSemidef) (hy : Y.PosDef) (hm : 1 < m) :
    sn (exponent (1/(2*m))/2) X ≤ (trace (X*Y)).re * sn m Y⁻¹ := by
  have hm' := zero_lt_one.trans hm
  have hq : 0 < 2*m := by positivity
  have hp := (exponent_range (one_div_pos.mpr hq).le
    ((div_lt_div_iff₀ hq (by norm_num : (0:ℝ)<2)).mpr (by linarith))).1
  have he : exponent (1/(2*m))/2 + exponent (1/(2*m))/(2*m) = 1 := by
    unfold exponent
    field_simp
  have hl := sn_product hp.le (by norm_num) hq he (CFC.sqrt X * CFC.sqrt Y) (CFC.sqrt Y⁻¹)
  rw [Matrix.mul_assoc,← (half_factor hy).2,(half_factor hy).1,Matrix.mul_one,
    (half_factor hy).2] at hl
  have hu := pow_le_pow_left₀ (Schatten.nonneg _ _) hl 2
  rw [score_square (zero_lt_one.trans hp) hx,mul_pow,gram_pair hx hy.posSemidef,
    score_square hq hy.inv.posSemidef,show 2*m/2 = m by ring] at hu
  exact hu

end Barrier.Nested


