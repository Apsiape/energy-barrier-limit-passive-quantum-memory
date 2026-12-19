import Barrier.ShellCombined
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

theorem common_pos (μ : Micro) (w x : ℝ) : 0 < common μ w x :=
  (Real.exp_pos _).trans_le (le_max_left _ _)

theorem data_eventually (μ : Micro) : ∀ᶠ z : ℝ in atTop,
    ∀ w x : ℝ, 0 ≤ w → w ≤ z → x ≤ 1 → Data μ w z (common μ w x) := by
  filter_upwards [eventually_ge_atTop (256:ℝ),eventually_ge_atTop (μ.dim:ℝ),
    eventually_ge_atTop ((uniformBounds μ).I₀:ℝ),eventually_ge_atTop (uniformBounds μ).J₀,
    eventually_ge_atTop (markovScale (uniformBounds μ)),eventually_ge_atTop sepConstant,
    eventually_ge_atTop DoubleCut.factor,eventually_ge_atTop (Real.exp 2)]
    with z h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  intro w x hw hz hx
  have ht := common_small μ hw hx
  exact ⟨⟨by linarith,common_pos _ _ _,ht⟩,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,hw,hz,
    (common_sq μ w x).trans (by rw [sq]; exact mul_le_of_le_one_right (common_pos μ w x).le ht)⟩

theorem distance_le (hw : μ.r ≤ w) (hm : patchThreshold μ w ≤ m) (hρ : State ρ) :
    distance periodic loc R P w m h ρ ≤ 1 := by
  have h := (patch_conditions μ (μ.range_ge.trans hw) hm).1
  exact avoid_target (by linarith : (0:ℝ) < 2*m) _ _ hρ

end Rate

end Barrier.Shell


