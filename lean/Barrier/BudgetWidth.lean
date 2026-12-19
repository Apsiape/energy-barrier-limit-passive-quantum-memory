import Barrier.BudgetMake
noncomputable section
open Matrix TwoD TwoD.B Set MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier.Multi
open SquareTrace Schatten
set_option linter.unusedSectionVars false
variable {A B D : Type} [Fintype A] [Fintype B] [Fintype D]
  [DecidableEq A] [DecidableEq B] [DecidableEq D]
variable {ρ σ τ X Y T U V : Op A} {a b c u v s t p q r : ℝ}
variable {f g : ℝ → Op A}

open Block Propagation
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
variable {H η ξ : Alg d} {B₀ : Block.Circuit d} {m T₀ : ℝ}

open Thermal Thermal.Visible
open scoped ComplexConjugate
variable {I : Type} [Fintype I] {P Q R : Finset S} {z : ℂ}
variable {J K : I → Alg d} {W G L M N : Alg d}

open Example
variable {A₁ A₂ F D₁ : Alg d}

open Thermal.Band Schedule
variable {μ : Micro} {n w : ℕ} {loc : S → Point μ n} {periodic : Bool}
variable {ℓ : S → ℕ} {h : Interaction d}

namespace Estimates
open Shell.Rate
variable {Z T₁ x y : ℝ} {j k : ℕ}


def minimumVolume (μ : Micro) := max (max (1024*Real.exp 8) (Real.exp 2))
  (max 32 (max (8*μ.z*termCost (uniformBounds μ))
    (max (Circuit.radius (uniformBounds μ)) (coefficient (uniformBounds μ)))))

def widthCoeff (μ : Micro) := 80/speed μ
def minimumWidth (μ : Micro) := max (2*μ.r) (windowSize μ)⁻¹

def momentCoeff (μ : Micro) := max 2 (3/Circuit.radius (uniformBounds μ))

theorem base_of (hz : minimumVolume μ ≤ Z) (hn : (n:ℝ) ≤ Z) (hw : (w:ℝ) ≤ Z) :
    Base μ n w Z := by
  simp only [minimumVolume,max_le_iff] at hz
  rcases hz with ⟨⟨ha,hb⟩,hc,hd,he,hf⟩
  exact ⟨⟨by linarith,Real.exp_pos _,tiny_le μ w⟩,ha,hb,hc,hd,he,hf,hn,hw⟩

theorem widthCoeff_pos (μ : Micro) : 0 < widthCoeff μ :=
  div_pos (by norm_num) (speed_pos μ)

theorem scaled (hZ : 0 < Z) (hw : widthCoeff μ*Real.log Z ≤ w) :
    Z^40*tiny μ w ≤ 1 := by
  have hs := speed_pos μ
  rw [widthCoeff,div_mul_eq_mul_div,div_le_iff₀ hs] at hw
  rw [← Real.exp_log (pow_pos hZ 40),Real.log_pow,tiny,← Real.exp_add,
    Real.exp_le_one_iff]
  push_cast
  linarith

theorem geometry (hw : minimumWidth μ ≤ (w:ℝ))
    (hm : momentCoeff μ * w ≤ m) : Geometry μ w (1/(2*m)) := by
  have hr := μ.range_ge
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hw
  have h₃ := Circuit.radius_pos (uniformBounds μ)
  have h₄ := (mul_le_mul_of_nonneg_right (le_max_left 2
    (3/Circuit.radius (uniformBounds μ))) (Nat.cast_nonneg w)).trans hm
  have h₅ := (mul_le_mul_of_nonneg_right (le_max_right 2
    (3/Circuit.radius (uniformBounds μ))) (Nat.cast_nonneg w)).trans hm
  rw [div_mul_eq_mul_div,div_le_iff₀ h₃] at h₅
  have ht : 1 < m := by linarith
  have hv : 0 < m := by linarith
  refine ⟨?_,by linarith,by exact_mod_cast (by linarith : (0:ℝ)<w),by positivity,?_,?_,?_⟩
  · exact_mod_cast (show 2*(⌊μ.r⌋₊:ℝ) ≤ (w:ℝ) by
      linarith [Nat.floor_le (show 0 ≤ μ.r by linarith)])
  · exact one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  · field_simp
    linarith
  · rw [mul_comm]
    exact (inv_le_iff_one_le_mul₀ (window_pos μ)).mp h₂

end Estimates

end Barrier.Multi


