import Barrier.FrameArea
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
open TwoD TwoD.B
namespace Barrier.Thermal.Band
open Planar Schatten Visible
set_option linter.unusedSectionVars false
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S} {h : Interaction d}
variable {μ : Micro} {L : ℕ} {periodic : Bool} {loc : S → Point μ L}
variable {R P U : Finset S} {i : Bool} {a b x y : Fin L} {r s t u k g w : ℕ}

variable {p V : ℝ} {l n m j : ℕ} {J : Finset S}

namespace PlanarScale
open _root_.Barrier.Thermal.Band.Frame
variable {E : Bool → Bool → Fin L} {z : S} {H C : ℝ}

structure Valid (μ : Micro) (w : ℕ) (p H C : ℝ) : Prop where
  parameters : Parameters μ w p (countFactor μ*H^2)
  exchange : 1/p ≤ s₀ (uniformBounds μ)
  positive : 0 < H
  log : 1 ≤ Real.log H
  upper : (w:ℝ) ≤ C*Real.log H
  fits : ((transverse w H+2*w+1:ℕ):ℝ) ≤ H

theorem scale_eventually (hC : 0 < C) :
    ∀ᶠ H : ℝ in atTop, widthFactor C*(Real.log H)^2 ≤ H := by
  have hw := widthFactor_pos hC
  have h := (isLittleO_log_rpow_rpow_atTop 2 (show (0:ℝ)<1 by norm_num)).bound (inv_pos.mpr hw)
  filter_upwards [h,eventually_gt_atTop (0:ℝ)] with H h₁ hH
  simp only [Real.norm_eq_abs,Real.rpow_two,Real.rpow_one,abs_of_nonneg (sq_nonneg (Real.log H)),
    abs_of_pos hH] at h₁
  exact (le_inv_mul_iff₀ hw).mp h₁

theorem exchange_pos (b : Bounds) : 0 < s₀ b := by
  have hm : 0 < b.m₀ := b.hm
  have hi : 0 < b.I₀ := b.hI
  have hj : 0 < b.J₀ := zero_lt_one.trans_le b.hJ
  unfold s₀
  positivity

def timeLimit (μ : Micro) :=
  min (1/2) (min ((planarLayout μ).duration μ) (s₀ (uniformBounds μ)))

theorem timeLimit_pos (μ : Micro) : 0 < timeLimit μ :=
  lt_min (by norm_num) (lt_min (Layout.duration_pos _ _) (exchange_pos _))

theorem valid_eventually (hD : μ.D = 2) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c ≥ c₀, ∀ᶠ H : ℝ in atTop,
      ∀ p : ℝ, 1 < p → 1/p ≤ timeLimit μ →
        Valid μ ⌈c*Real.log H⌉₊ p H (c+1) := by
  obtain ⟨c₀,hc₀,hc'⟩ := log_width (planarLayout μ) μ (countFactor μ)
  refine ⟨c₀,hc₀,?_⟩
  intro c hc
  have hc₁ := hc₀.trans_le hc
  filter_upwards [scale_eventually (show 0 < c+1 by linarith),
    eventually_gt_atTop (0:ℝ),Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)]
    with H hH hH' hl
  intro p hp hs
  let w := ⌈c*Real.log H⌉₊
  obtain ⟨h₁,h₂,h₃⟩ := (show 1/p ≤ 1/2 ∧ 1/p ≤ (planarLayout μ).duration μ ∧
      1/p ≤ s₀ (uniformBounds μ) by simpa [timeLimit] using hs)
  have hl' := zero_le_one.trans hl
  have hw : (w:ℝ) ≤ (c+1)*Real.log H := by
    have := Nat.ceil_lt_add_one (mul_nonneg hc₁.le hl')
    unfold w
    linarith
  have hready := hc' H hH' hl w ((mul_le_mul_of_nonneg_right hc hl').trans (Nat.le_ceil _))
  have q : Parameters μ w p (countFactor μ*H^2) := ⟨hready,hp,h₂,h₁,hD⟩
  exact ⟨q,h₃,hH',hl,hw,(transverse_le hH' hl q.width hw).trans hH⟩

end PlanarScale

end Barrier.Thermal.Band


