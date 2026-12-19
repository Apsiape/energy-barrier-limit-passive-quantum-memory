import Barrier.NestedReady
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

def ballRate (μ : Micro) : ℝ :=
  (8:ℝ)^μ.D * μ.occupancy * (uniformBounds μ).I₀ * (uniformBounds μ).J₀

theorem ballRate_nn (μ : Micro) : 0 ≤ ballRate μ := by
  have := zero_le_one.trans (uniformBounds μ).hJ
  unfold ballRate
  positivity

theorem ball_rate (μ : Micro) (hw : 1 ≤ (w:ℝ)) :
    ballScale μ w ≤ ballRate μ * (w:ℝ)^μ.D := by
  have hj := zero_le_one.trans (uniformBounds μ).hJ
  rw [ballScale,Nat.floor_natCast,siteVolume,ballRate]
  push_cast
  have ht := pow_le_pow_left₀ (by positivity) (show 4*((w:ℝ)+1) ≤ 8*w by linarith) μ.D
  rw [mul_pow (8:ℝ)] at ht
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg μ.occupancy))
      (Nat.cast_nonneg (uniformBounds μ).I₀)) hj).trans_eq
  ring

def floorRate (μ : Micro) :=
  max (momentCoeff μ) (2+12*adCost (uniformBounds μ)+2*ballRate μ)

theorem floorRate_pos (μ : Micro) : 0 < floorRate μ := by
  have := ballRate_nn μ
  have := adCost_pos (uniformBounds μ)
  exact lt_of_lt_of_le (by positivity) (le_max_right _ _)

theorem moments (hw : 1 ≤ (w:ℝ)) (hk : floorRate μ * (w:ℝ)^μ.D ≤ k) :
    patchThreshold μ w ≤ k ∧ momentCoeff μ*w ≤ k := by
  have h₁ := one_le_pow₀ hw (n := μ.D)
  have h₂ := le_self_pow₀ hw (show μ.D ≠ 0 by have := μ.high; omega)
  have h₃ := zero_le_one.trans h₁
  have h₄ := adCost_pos (uniformBounds μ)
  constructor
  · apply le_trans _ ((mul_le_mul_of_nonneg_right (le_max_right _ _) h₃).trans hk)
    unfold patchThreshold
    linarith only [ball_rate μ hw,h₁,mul_le_mul_of_nonneg_right h₂ h₄.le,
      mul_le_mul_of_nonneg_right h₁ h₄.le]
  · have hm : 0 ≤ momentCoeff μ := le_trans (by norm_num : (0:ℝ) ≤ 2) (le_max_left _ _)
    exact (mul_le_mul_of_nonneg_left h₂ hm).trans
      ((mul_le_mul_of_nonneg_right (le_max_left _ _) h₃).trans hk)

end Growth

end Barrier.Nested


