import Barrier.MomentSlope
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

theorem moment_deriv (hf : HasDerivAt f Y 0) (hu : IsUnit (f 0)) (hk : 0 < k) :
    HasDerivAt (fun t => (trace ((f t)⁻¹ ^ k)).re)
      (-(k:ℝ) * (trace (((f 0)⁻¹)^(k+1) * Y)).re) 0 := by
  have ht := power_deriv (inv_deriv hf hu) k
  rw [Matrix.mul_neg,trace_neg,Complex.neg_re,mul_neg,← neg_mul,← Matrix.mul_assoc,
    ← Matrix.mul_assoc,← pow_succ,Nat.sub_add_cancel hk,trace_mul_comm (_ * Y),
    ← Matrix.mul_assoc,← pow_succ'] at ht
  exact ht

theorem deriv_nonneg {g : ℝ → ℝ} (hg : HasDerivAt g a 0)
    (hl : ∀ t ∈ Icc (0:ℝ) 1, g 0 ≤ g t) : 0 ≤ a := by
  apply ge_of_tendsto hg.tendsto_slope_zero_right
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds (show (0:ℝ) < 1 by norm_num))] with t ht ht'
  have h₁ : 0 < t := ht
  have h₂ : t < 1 := ht'
  simp only [zero_add,smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr h₁.le) (sub_nonneg.mpr (hl t ⟨h₁.le,h₂.le⟩))

theorem trace_k (hx : X.PosSemidef) (hk : 0 < k) :
    (trace (X^k)).re = sn k X ^ k := by
  have ht := sn_trace_pos (by positivity : (0:ℝ) < k) hx
  rw [pp_nat hx,Real.rpow_natCast] at ht
  exact ht.symm

end Barrier.Nested


