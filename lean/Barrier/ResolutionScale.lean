import Barrier.ResolutionTransform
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

theorem degree_nn (μ : Micro) (C c : ℝ) : 0 ≤ degree μ C c := by
  have h₁ := Real.log_nonneg (treeFan_one μ.D Remote.bill_nn)
  have h₂ := rate_pos μ C c
  unfold degree fan
  positivity

theorem slope_nn (μ : Micro) (C c : ℝ) : 0 ≤ slope μ C c := by
  have h₁ := zero_le_one.trans (uniformBounds μ).hJ
  have h₂ := rate_pos μ C c
  unfold slope treeRate
  positivity

def constant (μ : Micro) (C c : ℝ) :=
  1+max (front μ*3^(degree μ C c)) (slope μ C c / 16 * 3^(μ.D-2))

theorem front_nn (μ : Micro) : 0 ≤ front μ := by unfold front; positivity

theorem constant_pos (μ : Micro) (C c : ℝ) : 0 < constant μ C c :=
  add_pos_of_pos_of_nonneg zero_lt_one
    ((mul_nonneg (front_nn μ) (by positivity)).trans (le_max_left _ _))

def factor (μ : Micro) (H : ℝ) := H^(μ.D-2) * (Real.log (2+H))^(2*μ.D+6)

theorem to_resolution (μ : Micro) (C c : ℝ) (hH : 1 ≤ H) (hp : 0 < p) :
    front μ * (2+H)^(degree μ C c) * Real.exp (slope μ C c/16 * (1/p) * Wide.growth μ (2+H)) ≤
      constant μ C c * H^(degree μ C c) *
        Real.exp (constant μ C c * (1/p) * factor μ H) := by
  have hh := zero_lt_one.trans_le hH
  have hc := front_nn μ
  have hs := slope_nn μ C c
  have ht := constant_pos μ C c
  have h₁ : front μ*3^(degree μ C c) ≤ constant μ C c :=
    (le_max_left _ _).trans (le_add_of_nonneg_left zero_le_one)
  have h₂ : slope μ C c / 16 * 3^(μ.D-2) ≤ constant μ C c :=
    (le_max_right _ _).trans (le_add_of_nonneg_left zero_le_one)
  have hl : front μ * (2+H)^(degree μ C c) ≤ constant μ C c * H^(degree μ C c) := by
    apply (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity : 0 ≤ 2+H)
      (by linarith : 2+H ≤ 3*H) (degree_nn μ C c)) hc).trans
    rw [Real.mul_rpow (by norm_num) hh.le,← mul_assoc]
    gcongr
  apply mul_le_mul hl (Real.exp_le_exp.mpr _) (by positivity) (by positivity)
  have hu := Real.log_nonneg (show 1 ≤ 2+H by linarith)
  calc
    _ ≤ slope μ C c/16 * (1/p) * ((3*H)^(μ.D-2) * (Real.log (2+H))^(2*μ.D+6)) := by
      unfold Wide.growth
      gcongr
      linarith
    _ = slope μ C c/16 * 3^(μ.D-2) * (1/p) * factor μ H := by
      rw [mul_pow,factor]
      ring
    _ ≤ _ := by unfold factor; gcongr

end Barrier.Resolution


