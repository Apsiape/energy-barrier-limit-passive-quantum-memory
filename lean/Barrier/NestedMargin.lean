import Barrier.NestedCharge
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

open Thermal.Band Schedule
variable {μ : Micro} {n w : ℕ} {loc : S → Point μ n} {periodic : Bool}
variable {ℓ : S → ℕ} {h : Interaction d} {F U D₀ : Finset S}

namespace Growth
open Shell.Rate Multi.Estimates
variable {Z u₀ C Y : ℝ} {q l j : ℕ}

def sizeRate (μ : Micro) :=
  (uniformBounds μ).I₀ * (uniformBounds μ).J₀ + (uniformBounds μ).d₀

def logRate (μ : Micro) (C : ℝ) := C*(1+8*sizeRate μ)+1

theorem region_formula (μ : Micro) (R : Finset S) :
    regionSize (uniformBounds μ) R = R.card * sizeRate μ := by
  unfold regionSize sizeRate
  ring

theorem sizeRate_nn (μ : Micro) : 0 ≤ sizeRate μ := by
  have hj := zero_le_one.trans (uniformBounds μ).hJ
  unfold sizeRate
  positivity

theorem margin_bound (μ : Micro) (R : Finset S) (w : ℕ) :
    margin μ R w ≤ (1+8*sizeRate μ) * ((R.card:ℝ)+1+w) := by
  rw [margin,region_formula]
  have hn := sizeRate_nn μ
  linarith only [mul_nonneg hn (Nat.cast_nonneg (α := ℝ) w),hn,Nat.cast_nonneg (α := ℝ) R.card]

theorem log_budget (hc : 0 ≤ C) (hk : (k:ℝ) ≤ C * (w:ℝ)^μ.D) (R : Finset S) :
    k * margin μ R w + 1 ≤ logRate μ C * ((R.card:ℝ)+1+w)^(μ.D+1) := by
  let z := (R.card:ℝ)+1+w
  have hz : 1 ≤ z := by unfold z; linarith [Nat.cast_nonneg (α := ℝ) w,Nat.cast_nonneg (α := ℝ) R.card]
  have h₁ : (k:ℝ) ≤ C * z^μ.D := hk.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (le_add_of_nonneg_left (by positivity)) _) hc)
  have h₂ : 0 ≤ margin μ R w := by
    have := regionSize_nonneg (uniformBounds μ) R
    unfold margin
    positivity
  have h₃ := mul_le_mul h₁ (margin_bound μ R w) h₂ ((Nat.cast_nonneg _).trans h₁)
  apply (add_le_add h₃ (one_le_pow₀ hz (n := μ.D+1))).trans_eq
  unfold z logRate
  rw [pow_succ]
  ring

end Growth

end Barrier.Nested


