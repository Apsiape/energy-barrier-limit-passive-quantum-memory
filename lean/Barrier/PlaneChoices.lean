import Barrier.PlanePower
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

theorem multiple_upper (μ : Micro) (hc : 0 < C) (hC : C+1 ≤ H)
    (hw : (W:ℝ)+1 ≤ H) : (multiple μ C W:ℝ) ≤ H^(μ.D+1) := by
  have h₀ : 1 ≤ H := by linarith
  have h₁ : (1+(W:ℝ))^μ.D ≤ H^μ.D := pow_le_pow_left₀ (by positivity) (by linarith) _
  have h₂ := Nat.ceil_lt_add_one (by positivity : 0 ≤ C*(1+(W:ℝ))^μ.D/2)
  have h₃ := mul_le_mul_of_nonneg_right hC (by positivity : 0 ≤ H^μ.D)
  unfold multiple
  rw [pow_succ]
  linarith [one_le_pow₀ h₀ (n := μ.D),mul_le_mul_of_nonneg_left h₁ hc.le,
    mul_nonneg hc.le (show 0 ≤ H^μ.D by positivity)]

def width (c H : ℝ) := ⌈c*Real.log H⌉₊

structure Choices (μ : Micro) (C c H : ℝ) (N : ℕ) : Prop where
  large : 1 ≤ H
  area_le : area μ ≤ H
  collar : Rate.collar μ N ≤ c
  scale : Rate.thresholds μ H (width c H)
  lower : patchThreshold μ (width c H) ≤ (multiple μ C (width c H):ℝ)
  upper : (multiple μ C (width c H):ℝ) ≤ H^(μ.D+1)
  valid : Valid μ (width c H) (2*(multiple μ C (width c H):ℝ)) H (c+1)

theorem choices (hD : μ.D = 2) (N : ℕ) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ C ≥ powerMin μ, ∀ c ≥ c₀,
      ∀ᶠ H : ℝ in atTop, Choices μ C c H N := by
  obtain ⟨x,hx,hv⟩ := valid_eventually hD
  refine ⟨max x (Rate.collar μ N),hx.trans_le (le_max_left _ _),?_⟩
  intro C hC c hc
  obtain ⟨hx',hc'⟩ := max_le_iff.mp hc
  filter_upwards [hv c hx',Rate.thresholds_eventually μ (hx.trans_le hx'),
    eventually_ge_atTop (1:ℝ),eventually_ge_atTop (area μ),eventually_ge_atTop (C+1)]
    with H h₁ h₂ h₃ h₄ h₅
  let W := width c H
  obtain ⟨hl,ht⟩ := multiple_lower hC W
  have hm := (patch_conditions μ (μ.range_ge.trans h₂.1) hl).1
  have hv' : Valid μ W (2*(multiple μ C W:ℝ)) H (c+1) := h₁ _ (by linarith) ht
  have hw : (W:ℝ)+1 ≤ H := by
    have := hv'.fits
    push_cast at this
    linarith [Nat.cast_nonneg (α := ℝ) (transverse W H), Nat.cast_nonneg (α := ℝ) W]
  exact ⟨h₃,h₄,hc',h₂,hl,multiple_upper _ ((powerMin_pos μ).trans_le hC) h₅ hw,hv'⟩

end Plane

end Barrier.Shell


