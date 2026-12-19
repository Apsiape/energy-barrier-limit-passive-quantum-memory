import Barrier.ResolutionSpan
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
open TwoD TwoD.B
namespace Barrier.Resolution
open Shell Shell.Plane Nested.Growth Wide Broad
open Thermal Thermal.Band Propagation
open Planar Schatten Visible
set_option linter.unusedSectionVars false
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S} {h : Interaction d}
variable {μ : Micro} {L : ℕ} {periodic : Bool} {loc : S → Point μ L}
variable {R P U : Finset S} {i j : Fin μ.D} {a b : Point μ L} {x y : S} {M N : Finset S} {r s t u k g w m n l : ℕ} {p : ℝ}


open Thermal.Band.PlanarScale
variable {V : Set (Point μ L)} {c C H : ℝ}
def wide (μ : Micro) (C c H : ℝ) := Wide.width (Plane.width c H) (Wide.levels H) (span μ C c H)
def radius (μ : Micro) (C c H : ℝ) := Wide.reach (Plane.width c H) (Wide.levels H) (span μ C c H)

def coeff (μ : Micro) (C c : ℝ) :=
  216*(c+1)+(depthFactor+48)*(spanRate μ C c)

theorem wide_le (hC : threshold μ ≤ C) (hc : 0 < c) (hH : 0 < H) (hl : 1 ≤ Real.log H)
    (hw : 1 ≤ (Plane.width c H:ℝ)) :
    (wide μ C c H:ℝ) ≤ coeff μ C c * (Real.log H)^(μ.D+3) := by
  have hd : (Wide.levels H:ℝ) + 48 ≤ (depthFactor+48)*Real.log H := by
    unfold Wide.levels
    linarith [PlanarScale.depth_le hH hl]
  have he := span_le hC hc hl hw
  have hf := (Nested.Growth.width_le hc hl).trans
    (mul_le_mul_of_nonneg_left (le_self_pow₀ hl (by omega : μ.D+3 ≠ 0)) (by positivity))
  unfold wide Wide.width coeff
  push_cast
  apply (add_le_add (mul_le_mul_of_nonneg_left hf (by norm_num : (0:ℝ) ≤ 216))
    (mul_le_mul hd he (by positivity) (by have := depthFactor_pos; positivity))).trans_eq
  rw [pow_succ _ (μ.D+2)]
  ring

theorem wide_fits (hC : threshold μ ≤ C) (hc : 0 < c) :
    ∀ᶠ H : ℝ in atTop, wide μ C c H ≤ ⌊4*H⌋₊ := by
  have ht := (Real.isLittleO_pow_log_id_atTop (n := μ.D+3)).bound
    (show 0 < (|coeff μ C c|+1)⁻¹ by positivity)
  filter_upwards [ht,Nested.Growth.width_limits μ hc,eventually_ge_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with H he hw hH hl
  have h₁ := zero_lt_one.trans_le hH
  have h₂ := zero_lt_one.trans_le hl
  simp only [id,Real.norm_eq_abs,abs_of_pos h₁,abs_of_pos (pow_pos h₂ _)] at he
  apply Nat.le_floor
  apply (wide_le hC hc h₁ hl (μ.range_ge.trans hw.1)).trans
  apply (mul_le_mul_of_nonneg_right (show coeff μ C c ≤ |coeff μ C c|+1 by
    linarith [le_abs_self (coeff μ C c)]) (pow_nonneg h₂.le _)).trans
  exact ((le_inv_mul_iff₀ (by positivity : 0 < |coeff μ C c|+1)).mp he).trans (by linarith)

end Barrier.Resolution


