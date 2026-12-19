import Barrier.OptimumState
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

theorem density_pair (hw : W.PosDef) (H M : Alg d) (hk : 0 < k) :
    let s := 1/(2*(k:ℝ))
    trace (Multi.weighted (density H W k) H s * M) =
      trace (base H W k ^ (k+1) * test H M s) := by
  intro s
  rw [Multi.weighted,density_power hw H hk,test,Matrix.mul_assoc,
    Matrix.mul_assoc,trace_mul_comm (flow H (-(s:ℂ)))]
  simp only [Matrix.mul_assoc]

theorem density_trace (hw : W.PosDef) (H : Alg d) (hk : 1 < k) :
    let s := 1/(2*(k:ℝ))
    (trace (Multi.weighted (density H W k) H s * W)).re = (cost H W k)⁻¹ := by
  intro s
  rw [density_pair hw H W (by omega),pow_succ,Matrix.mul_assoc,base_cancel hw,
    Matrix.mul_smul,Matrix.mul_one,trace_smul,← density,(density_state hw H hk).2,
    Complex.real_smul,mul_one,Complex.ofReal_re]

theorem density_self (hw : W.PosDef) (H : Alg d) (hk : 1 < k) :
    let s := 1/(2*(k:ℝ))
    (trace (Multi.weighted (density H W k) H s * scaled H W k)).re = 1 := by
  intro s
  rw [scaled,Matrix.mul_smul,trace_smul,Complex.real_smul,Complex.re_ofReal_mul,
    density_trace hw H hk]
  exact mul_inv_cancel₀ (cost_pos hw H (by positivity : (0:ℝ) < k)).ne'

theorem Optimal.upper (ho : Optimal P Q H W k Φ) (hw : W.PosDef) (hk : 1 < k)
    (hΨ : Ψ ∈ Nested.feasible d P Q) :
    let s := 1/(2*(k:ℝ))
    (trace (Multi.weighted (density H (Φ W) k) H s * Ψ W)).re ≤ (cost H (Φ W) k)⁻¹ := by
  intro s
  have hp := ho.pd hw
  have hk' : 0 < k := by omega
  rw [← density_trace hp H hk,density_pair hp H _ hk',density_pair hp H _ hk']
  simp only [base,smul_pow,Matrix.smul_mul,trace_smul,Complex.real_smul,Complex.re_ofReal_mul]
  have hc := cost_pos hp H (by positivity : (0:ℝ) < k)
  exact mul_le_mul_of_nonneg_left (first_variation ho hw hk' hΨ) (by positivity)

theorem adjacent (ho : Optimal P Q H W k Φ) (ho' : Optimal R Q H W k Ψ)
    (hw : W.PosDef) (hk : 1 < k) (hr : P ⊆ R) :
    let s := 1/(2*(k:ℝ))
    (trace (Multi.weighted (density H (Φ W) k) H s * scaled H (Ψ W) k)).re ≤
      cost H (Ψ W) k / cost H (Φ W) k := by
  intro s
  rw [scaled,Matrix.mul_smul,trace_smul,Complex.real_smul,Complex.re_ofReal_mul,div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (ho.upper hw hk (feasible_mono _ hr _ ho'.feasible))
    (Schatten.nonneg _ _)

end Barrier.Nested


