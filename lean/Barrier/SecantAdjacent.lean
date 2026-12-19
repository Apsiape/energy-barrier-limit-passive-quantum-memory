import Barrier.SecantRelative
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

theorem base_inverse (hw : W.PosDef) (H : Alg d) (hk : 0 < k) :
    (base H W k)⁻¹ = test H (scaled H W k) (1/(2*(k:ℝ))) := by
  have hc := cost_pos hw H (by positivity : (0:ℝ) < k)
  apply Matrix.inv_eq_right_inv
  have ht (s : ℝ) : test H (scaled H W k) s = cost H W k • test H W s := by
    rw [test,scaled,Matrix.mul_smul,Matrix.smul_mul,test]
  rw [ht,Matrix.mul_smul,base_cancel hw,smul_smul,mul_inv_cancel₀ hc.ne',one_smul]

theorem raw_entropy (ho : Optimal P Q H W k Φ) (ho' : Optimal R Q H W k Ψ)
    (hw : W.PosDef) (hk : 1 < k) (hr : P ⊆ R) :
    QIT.relEnt (density H (Φ W) k) (density H (Ψ W) k) ≤
      k * Real.log (cost H (Ψ W) k / cost H (Φ W) k) := by
  have hp := ho.pd hw
  have hp' := ho'.pd hw
  have he : 0 < k := by omega
  have ht := adjacent ho ho' hw hk hr
  dsimp only at ht
  apply entropy_secant (density_state hp H hk) (density_pd hp H he) (base_pd hp' H he)
    (div_pos (cost_pos hp' H (by positivity)) (cost_pos hp H (by positivity))) he
  rw [density_power hp H he,base_inverse hp' H he,← density_pair hp H _ he]
  exact ht

theorem entropy_order (h : State ρ) (hx : X.PosDef) (hy : Y.PosDef) (k : ℕ)
    (ha : 0 < a) (he : X ≤ a • Y) :
    QIT.relEnt ρ (Y^k) ≤ QIT.relEnt ρ (X^k) + k * Real.log a := by
  have := h.inhabited
  have hl : QIT.mlog X ≤ QIT.mlog (a • Y) := CFC.log_le_log he hx.isStrictlyPositive
  rw [QIT.mlog_smul hy ha] at hl
  have hr := trace_mul_pos h.1.nonneg (sub_nonneg.mpr hl)
  rw [Matrix.mul_sub,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_one,trace_sub,trace_add,
    trace_smul,h.2,Complex.real_smul,mul_one,Complex.sub_re,Complex.add_re,
    Complex.ofReal_re] at hr
  simp only [QIT.relEnt,log_nat hy,log_nat hx,Matrix.mul_sub,Matrix.mul_smul,trace_sub,
    trace_smul,Complex.real_smul,Complex.sub_re,Complex.re_ofReal_mul]
  linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hr]

end Barrier.Nested


