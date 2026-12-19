import Barrier.IdleLimit
noncomputable section
open Matrix TwoD TwoD.B Set MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier.Idle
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
open Complex.HadamardThreeLines

theorem pair_witness (hm : 1 < m) (hx : X.PosSemidef) :
    (trace (X * positivePower (positivePower X m) (1-1/m))).re = sn m X ^ m := by
  have hp := zero_lt_one.trans hm
  have hh := Real.HolderConjugate.conjExponent hm
  have he : 1-1/m = 1/Real.conjExponent m := by
    rw [one_div,one_div]
    linarith [hh.inv_add_inv_eq_one]
  have ht : 0 ≤ 1-1/m := he.symm ▸ (one_div_pos.mpr hh.symm.pos).le
  have ha := pp_add hx (show (0:ℝ) ≤ 1 by norm_num) (mul_nonneg hp.le ht)
  rw [pp_one hx,show 1+m*(1-1/m) = m by field_simp; ring] at ha
  rw [pp_mul hx hp.le ht,ha,sn_trace_pos hp hx]

theorem witness_size (hx : X.PosSemidef) (hm : m.HolderConjugate q)
    (ht : Y.PosSemidef) (heq : trace Y = trace (positivePower X m)) :
    sn q (positivePower Y (1-1/m)) = sn m X ^ (m-1) := by
  have hp := hm.pos
  have hq := hm.symm.pos
  have he : 1-1/m = 1/q := by
    rw [one_div,one_div]
    linarith [hm.inv_add_inv_eq_one]
  apply (Real.rpow_left_inj (Schatten.nonneg _ _)
    (Real.rpow_nonneg (Schatten.nonneg _ _) _) hq.ne').mp
  rw [he,sn_trace_pos hq (pp_nonneg ht (one_div_pos.mpr hq).le),
    pp_mul ht (one_div_pos.mpr hq).le hq.le,one_div,inv_mul_cancel₀ hq.ne',pp_one ht,
    heq,← Real.rpow_mul (Schatten.nonneg _ _)]
  have hu : (m-1)*q = m := by
    field_simp at he
    linarith
  rw [hu,sn_trace_pos hp hx]

end Barrier.Idle


