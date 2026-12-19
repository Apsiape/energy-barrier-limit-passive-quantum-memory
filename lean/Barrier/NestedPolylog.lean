import Barrier.NestedUniversal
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

def momentRate (μ : Micro) (c : ℝ) := (floorRate μ+1) * (c+1)^μ.D
def depthRate (μ : Micro) (q : ℕ) (c : ℝ) := (momentRate μ c + 1) * (q+1) + 1
def totalRate (μ : Micro) (q : ℕ) (c : ℝ) := depthRate μ q c * (100*(c+1))

theorem width_le (hc : 0 < c) (hy : 1 ≤ Real.log Y) :
    (⌈c*Real.log Y⌉₊:ℝ) ≤ (c+1)*Real.log Y := by
  have hh := zero_le_one.trans hy
  linarith [Nat.ceil_lt_add_one (mul_nonneg hc.le hh)]

theorem poly_moment (hw : 1 ≤ (w:ℝ)) (hu : (w:ℝ) ≤ (c+1)*Real.log Y) (μ : Micro) :
    (moment μ w : ℝ) ≤ momentRate μ c * (Real.log Y)^μ.D := by
  have hc := floorRate_pos μ
  apply (moment_le μ hw).trans
  rw [momentRate,mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hu _) (by positivity)

theorem poly_length (hy : 1 ≤ Real.log Y) (hw : 1 ≤ (w:ℝ))
    (hu : (w:ℝ) ≤ (c+1)*Real.log Y) (μ : Micro) (q : ℕ) :
    (length q (moment μ w) Y : ℝ) ≤ depthRate μ q c * (Real.log Y)^(μ.D+1) := by
  have hp := zero_lt_one.trans_le hy
  have ht := add_le_add (poly_moment hw hu μ) (one_le_pow₀ hy (n := μ.D))
  rw [← add_one_mul] at ht
  unfold length depthRate
  rw [Real.log_pow]
  push_cast
  apply (Nat.ceil_lt_add_one (by positivity)).le.trans
  apply (add_le_add (mul_le_mul_of_nonneg_right ht
    (show 0 ≤ ((q:ℝ)+1)*Real.log Y by positivity)) (one_le_pow₀ hy (n := μ.D+1))).trans_eq
  rw [pow_succ]
  ring

theorem poly_width (hc : 0 < c) (hy : 1 ≤ Real.log Y)
    (hw : 1 ≤ (⌈c*Real.log Y⌉₊:ℝ)) (μ : Micro) (q : ℕ) :
    (widthTotal μ q ⌈c*Real.log Y⌉₊ Y:ℝ) ≤ totalRate μ q c * (Real.log Y)^(μ.D+2) := by
  have h := width_le hc hy
  have ht := poly_length hy hw h μ q
  unfold widthTotal totalRate
  push_cast
  apply (mul_le_mul ht (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 100))
    (by positivity) ((Nat.cast_nonneg _).trans ht)).trans_eq
  rw [pow_succ _ (μ.D+1)]
  ring

end Growth

end Barrier.Nested


