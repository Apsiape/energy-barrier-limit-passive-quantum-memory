import Barrier.SecantLog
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

theorem secant_aux (h : State ρ) (hp : ρ.PosDef) (hx : X.PosDef)
    (ha : 0 < a)
    (ht : (trace (positivePower ρ (1+1/m) * X⁻¹)).re ≤ a) :
    (trace (ρ * ((1/m) • QIT.mlog ρ - QIT.mlog X))).re ≤ Real.log a := by
  have := h.inhabited
  have hh : ((1+1/m) • QIT.mlog ρ).IsHermitian :=
    (log_herm _).smul (by simp [IsSelfAdjoint])
  have he := pair_entropy h hp hh (log_herm (a • X)).neg (by
    rw [exp_scaled_log hp,exp_neg_log (hx.smul ha),inv_scale hx ha,Matrix.mul_smul,
      trace_smul,Complex.real_smul,Complex.re_ofReal_mul,inv_mul_le_iff₀ ha,mul_one]
    exact ht)
  rw [QIT.mlog_smul hx ha,add_smul,one_smul,show
      -QIT.mlog ρ + (QIT.mlog ρ + (1/m) • QIT.mlog ρ + -(Real.log a • (1:Op A) + QIT.mlog X)) =
      ((1/m) • QIT.mlog ρ - QIT.mlog X) - Real.log a • (1:Op A) by abel,
    Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,trace_sub,trace_smul,h.2,
    Complex.real_smul,mul_one,Complex.sub_re,Complex.ofReal_re] at he
  exact sub_nonpos.mp he

theorem entropy_secant (h : State ρ) (hp : ρ.PosDef) (hx : X.PosDef)
    (ha : 0 < a) (hk : 0 < k)
    (ht : (trace (positivePower ρ (1+2*(1/(2*(k:ℝ)))) * X⁻¹)).re ≤ a) :
    QIT.relEnt ρ (X^k) ≤ k * Real.log a := by
  have hm : 0 < (k:ℝ) := by positivity
  rw [show 2*(1/(2*(k:ℝ))) = 1/(k:ℝ) by field_simp] at ht
  have he := mul_le_mul_of_nonneg_left (secant_aux h hp hx ha ht) hm.le
  rw [← Complex.re_ofReal_mul,← Complex.real_smul,← trace_smul,← Matrix.mul_smul,
    smul_sub,smul_smul,mul_one_div_cancel hm.ne',one_smul,← log_nat hx] at he
  exact he

end Barrier.Nested


