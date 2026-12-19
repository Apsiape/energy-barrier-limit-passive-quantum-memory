import Barrier.ShellStatic
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
open TwoD TwoD.B
namespace Barrier.Shell
open Schatten Propagation SquareTrace
set_option linter.unusedSectionVars false
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S} {h : Interaction d}
variable {μ : Micro} {L : ℕ} {periodic : Bool} {loc : S → Point μ L}
variable {R P X Y Q F : Finset S} {w u v : ℝ} {i j m : ℕ} {ρ σ : Alg d}

namespace Plane
open Thermal.Band.PlanarScale
variable {H C c p : ℝ} {W : ℕ} {U : Finset S}

def baseVolume (μ : Micro) :=
  (4:ℝ)^μ.D * μ.occupancy * (uniformBounds μ).I₀ * (uniformBounds μ).J₀

def baseCost (μ : Micro) := 2 + 8*adCost (uniformBounds μ) + 2*baseVolume μ

def multiple (μ : Micro) (C : ℝ) (W : ℕ) := ⌈C*(1+(W:ℝ))^μ.D/2⌉₊

def powerMin (μ : Micro) := 2*max (baseCost μ) (timeLimit μ)⁻¹

theorem powerMin_pos (μ : Micro) : 0 < powerMin μ :=
  mul_pos (by norm_num) ((inv_pos.mpr (timeLimit_pos μ)).trans_le (le_max_right _ _))

theorem ball_eq (μ : Micro) (W : ℕ) :
    ballScale μ W = baseVolume μ * (1+(W:ℝ))^μ.D := by
  rw [ballScale,siteVolume,Nat.floor_natCast,baseVolume]
  push_cast
  rw [mul_pow,add_comm (W:ℝ)]
  ring

theorem threshold_bound (μ : Micro) (W : ℕ) :
    patchThreshold μ W ≤ baseCost μ * (1+(W:ℝ))^μ.D := by
  have h₀ : 1 ≤ 1+(W:ℝ) := by simp
  have h₁ := le_self_pow₀ h₀ (show μ.D ≠ 0 by have := μ.high;omega)
  have h₂ := mul_le_mul_of_nonneg_right h₁ (adCost_pos (uniformBounds μ)).le
  rw [patchThreshold,ball_eq,baseCost]
  linarith [adCost_pos (uniformBounds μ),Nat.cast_nonneg (α := ℝ) W]

theorem multiple_lower (hc : powerMin μ ≤ C) (W : ℕ) :
    patchThreshold μ W ≤ (multiple μ C W:ℝ) ∧
    1/(2*(multiple μ C W:ℝ)) ≤ timeLimit μ := by
  have h₀ : 1 ≤ 1+(W:ℝ) := by simp
  have h₁ : max (baseCost μ) (timeLimit μ)⁻¹ ≤ C/2 := by unfold powerMin at hc; linarith
  have h₂ : (C/2)*(1+(W:ℝ))^μ.D ≤ (multiple μ C W:ℝ) := by
    rw [div_mul_eq_mul_div]
    exact Nat.le_ceil _
  have h₃ := inv_pos.mpr (timeLimit_pos μ)
  have h₄ := (max_le_iff.mp h₁).2
  have h₅ := h₄.trans ((le_mul_of_one_le_right (h₃.le.trans h₄) (one_le_pow₀ h₀)).trans h₂)
  constructor
  · exact (threshold_bound _ _).trans ((mul_le_mul_of_nonneg_right
      (max_le_iff.mp h₁).1 (by positivity)).trans h₂)
  rw [one_div,inv_le_comm₀ (by linarith) (timeLimit_pos μ)]
  linarith

end Plane

end Barrier.Shell


