import Barrier.ShellQuant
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

namespace Rate
variable {z t α β x y : ℝ} {n l k : ℕ}

variable {H c : ℝ}

def power (μ : Micro) := (μ.D+1)*46

def collar (μ : Micro) (k : ℕ) := ((power μ:ℝ)+k)/(rate μ/32)

theorem collar_nn (μ : Micro) (k : ℕ) : 0 ≤ collar μ k := by
  have := rate_pos μ
  unfold collar
  positivity

theorem absorb (hH : 1 ≤ H) (hc : collar μ k ≤ c) (hw : c*Real.log H ≤ w) :
    (H^(μ.D+1))^46 * Real.exp (-(rate μ/32)*w) ≤ (H^k)⁻¹ := by
  have hq : 0 < rate μ/32 := by have := rate_pos μ; positivity
  have hr := (div_le_iff₀ hq).mp hc
  have hl := Real.log_nonneg hH
  have hH' := zero_lt_one.trans_le hH
  have he : ((power μ:ℝ)+k)*Real.log H ≤ (rate μ/32)*w := by
    apply (mul_le_mul_of_nonneg_right hr hl).trans
    rw [mul_comm c, mul_assoc]
    exact mul_le_mul_of_nonneg_left hw hq.le
  rw [← pow_mul,← power,← Real.exp_log (pow_pos hH' (power μ)),← Real.exp_add,
    ← Real.exp_log (pow_pos hH' k),← Real.exp_neg,Real.log_pow,Real.log_pow,Real.exp_le_exp]
  linarith

def thresholds (μ : Micro) (H w : ℝ) :=
  μ.r ≤ w ∧ w ≤ H^(μ.D+1) ∧
  ∀ x : ℝ, x ≤ 1 → Data μ w (H^(μ.D+1)) (common μ w x)

theorem thresholds_eventually (μ : Micro) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ H : ℝ in atTop, thresholds μ H ⌈c*Real.log H⌉₊ := by
  have ha := (tendsto_pow_atTop (show μ.D+1 ≠ 0 by omega) (α := ℝ)).eventually
    (data_eventually μ)
  have hb := Real.tendsto_log_atTop.const_mul_atTop hc
  have he := (isLittleO_log_rpow_atTop (show (0:ℝ)<1 by norm_num)).bound
    (by positivity : (0:ℝ)<(c+1)⁻¹)
  filter_upwards [ha,Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    hb.eventually (eventually_ge_atTop μ.r),he,eventually_ge_atTop (1:ℝ)]
    with H h₁ hl h₂ h₃ hH
  have hw := Nat.le_ceil (c*Real.log H)
  have hr := zero_le_one.trans hl
  have hu : (⌈c*Real.log H⌉₊:ℝ) ≤ H := by
    simp only [Real.norm_eq_abs,Real.rpow_one,abs_of_nonneg hr,abs_of_nonneg (zero_le_one.trans hH)] at h₃
    have := (le_inv_mul_iff₀ (by positivity : 0 < c+1)).mp h₃
    linarith [Nat.ceil_lt_add_one (mul_nonneg hc.le hr)]
  have hv : (⌈c*Real.log H⌉₊:ℝ) ≤ H^(μ.D+1) :=
    hu.trans (le_self_pow₀ hH (by omega))
  exact ⟨h₂.trans hw,hv,fun x hx => h₁ _ x (Nat.cast_nonneg _) hv hx⟩

end Rate

end Barrier.Shell


