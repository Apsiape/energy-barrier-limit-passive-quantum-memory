import Barrier.WidePatch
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

def threshold (μ : Micro) := max (powerMin μ) (2*floorRate μ)
def ceiling (μ : Micro) (C : ℝ) := C*2^μ.D/2+1

theorem threshold_pos (μ : Micro) : 0 < threshold μ :=
  (powerMin_pos μ).trans_le (le_max_left _ _)

theorem ceiling_pos (hC : threshold μ ≤ C) : 0 < ceiling μ C := by
  have := (threshold_pos μ).trans_le hC
  unfold ceiling
  positivity

theorem bounds (hC : threshold μ ≤ C) (hw : 1 ≤ (w:ℝ)) :
    floorRate μ*(w:ℝ)^μ.D ≤ multiple μ C w ∧
    (multiple μ C w:ℝ) ≤ ceiling μ C*(w:ℝ)^μ.D := by
  have hp := (threshold_pos μ).trans_le hC
  have hc : floorRate μ ≤ C/2 := by linarith [(le_max_right _ _).trans hC]
  have h₀ := floorRate_pos μ
  have hm : (w:ℝ)^μ.D ≤ (1+(w:ℝ))^μ.D :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  have hn : (1+(w:ℝ))^μ.D ≤ (2*(w:ℝ))^μ.D :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  rw [mul_pow] at hn
  constructor
  · apply (mul_le_mul hc hm (by positivity) (by positivity)).trans
    rw [div_mul_eq_mul_div]
    exact Nat.le_ceil _
  apply (Nat.ceil_lt_add_one (by positivity : 0 ≤ C*(1+(w:ℝ))^μ.D/2)).le.trans
  unfold ceiling
  rw [add_one_mul,div_mul_eq_mul_div,mul_assoc]
  exact add_le_add (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hn hp.le)
    (by norm_num)) (one_le_pow₀ hw)

def steps (μ : Micro) (k : ℕ) (H : ℝ) :=
  ⌈((μ.D:ℝ)+1)*(2*(k:ℝ))*Real.log H⌉₊

def span (μ : Micro) (C c H : ℝ) :=
  steps μ (multiple μ C (Plane.width c H)) H * (100*Plane.width c H)

theorem steps_ok (μ : Micro) (hk : 1 < (k:ℝ)) (hl : 1 ≤ Real.log H) :
    ((k:ℝ)+1)*Real.log (H^(μ.D+1)) ≤ steps μ k H := by
  rw [Real.log_pow,Nat.cast_add,Nat.cast_one]
  apply le_trans _ (Nat.le_ceil _)
  rw [← mul_assoc,mul_comm ((k:ℝ)+1)]
  gcongr
  linarith

theorem span_ge (μ : Micro) (hk : 1 < (k:ℝ)) (hl : 1 ≤ Real.log H) (w : ℕ) :
    w ≤ steps μ k H * (100*w) := by
  have ht : 1 ≤ steps μ k H := Nat.one_le_iff_ne_zero.mpr
    (Nat.ceil_pos.mpr (by have := zero_lt_one.trans_le hl; positivity)).ne'
  exact (show w ≤ 100*w by omega).trans (Nat.le_mul_of_pos_left _ ht)

end Barrier.Resolution


