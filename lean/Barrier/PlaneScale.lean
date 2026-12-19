import Barrier.PlaneEstimate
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

theorem degree_nn (μ : Micro) (c : ℝ) : 0 ≤ degree μ c := by
  have h₁ := Real.log_nonneg (treeFan_one 4 (by norm_num : (0:ℝ) ≤ 32))
  have h₂ := depthFactor_pos.trans_le (depth_bill μ (c+1))
  unfold degree
  positivity

def constant (μ : Micro) (c : ℝ) :=
  1+max (coeff μ*3^(degree μ c)) (slope μ c)

theorem coeff_nn (μ : Micro) : 0 ≤ coeff μ := by unfold coeff; positivity

theorem constant_pos (μ : Micro) (c : ℝ) : 0 < constant μ c :=
  add_pos_of_pos_of_nonneg zero_lt_one
    ((mul_nonneg (coeff_nn μ) (by positivity)).trans (le_max_left _ _))

theorem to_resolution (μ : Micro) (c : ℝ) (hH : 1 ≤ H) (hp : 0 < p) :
    coeff μ * (2+H)^(degree μ c) * Real.exp (slope μ c * (1/p) * (Real.log (2+H))^4) ≤
      constant μ c * H^(degree μ c) *
        Real.exp (constant μ c * (1/p) * (Real.log (2+H))^4) := by
  have hh := zero_lt_one.trans_le hH
  have hc := coeff_nn μ
  have ht := constant_pos μ c
  have h₁ : coeff μ*3^(degree μ c) ≤ constant μ c :=
    (le_max_left _ _).trans (le_add_of_nonneg_left zero_le_one)
  have h₂ : slope μ c ≤ constant μ c :=
    (le_max_right _ _).trans (le_add_of_nonneg_left zero_le_one)
  have hl : coeff μ * (2+H)^(degree μ c) ≤ constant μ c * H^(degree μ c) := by
    apply (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity : 0 ≤ 2+H)
      (by linarith : 2+H ≤ 3*H) (degree_nn μ c)) hc).trans
    rw [Real.mul_rpow (by norm_num) hh.le,← mul_assoc]
    gcongr
  exact mul_le_mul hl (Real.exp_le_exp.mpr (by gcongr)) (by positivity) (by positivity)

end Plane

end Barrier.Shell


