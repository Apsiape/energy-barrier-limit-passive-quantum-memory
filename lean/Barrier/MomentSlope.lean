import Barrier.InverseMoment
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

theorem inv_deriv (hf : HasDerivAt f Y 0) (hu : IsUnit (f 0)) :
    HasDerivAt (fun t => (f t)⁻¹) (-( (f 0)⁻¹ * Y * (f 0)⁻¹)) 0 := by
  simp only [nonsing_inv_eq_ringInverse]
  have he : Ring.inverse (f 0) = ↑hu.unit⁻¹ := Ring.inverse_unit hu.unit
  rw [he]
  exact (hasFDerivAt_ringInverse (𝕜 := ℝ) hu.unit).comp_hasDerivAt _ hf

def readingCLM (A : Type) [Fintype A] [DecidableEq A] : Op A →L[ℝ] ℝ :=
  Complex.reCLM.comp (traceLinearMap A ℝ ℂ).toContinuousLinearMap

theorem power_deriv (hf : HasDerivAt f Y 0) (k : ℕ) :
    HasDerivAt (fun t => (trace (f t ^ k)).re)
      (k * (trace ((f 0)^(k-1) * Y)).re) 0 := by
  have ht := (readingCLM A).hasFDerivAt.comp_hasDerivAt _ (hf.pow' k)
  convert! ht using 1
  rw [map_sum]
  have he (i : ℕ) (hi : i ∈ Finset.range k) :
      readingCLM A ((f 0)^(k.pred-i) * Y * (f 0)^i) = (trace ((f 0)^(k-1) * Y)).re := by
    change (trace ((f 0)^(k.pred-i) * Y * (f 0)^i)).re = _
    rw [trace_mul_comm,← Matrix.mul_assoc,← pow_add,show i+(k.pred-i) = k-1 by
      have := Finset.mem_range.mp hi
      rw [Nat.pred_eq_sub_one]
      omega]
  rw [Finset.sum_congr rfl he,Finset.sum_const,Finset.card_range,nsmul_eq_mul]

end Barrier.Nested


