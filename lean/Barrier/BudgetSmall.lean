import Barrier.BudgetNear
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


theorem Base.waist (h : Base μ n w Z) (hp : 0 ≤ p) (hp' : p ≤ Z) :
    Bound Z (tiny μ w) 3 1 (16*p*Real.exp (-(windowSize μ*w))*Real.exp 2) := by
  have h₁ := h.num (by norm_num) (by norm_num : (16:ℝ) ≤ 32)
  have h₂ := h.base hp hp'
  have h₃ := h.base (Real.exp_pos _).le h.cap
  have ht := (h.error h.pos.le le_rfl).sq.smaller (Real.exp_pos _).le
    (tiny_bound (speed_bounds μ).2.2 w)
  exact (((h₁.mul h₂).mul ht).mul h₃).relax (by decide) (by norm_num)

theorem Base.tail_size (h : Base μ n w Z) (hw : 1 ≤ windowSize μ*w) :
    Bound Z (tiny μ w) 1 1 (tailCost (windowSize μ*w)) := by
  have hi : Real.sqrt 2 ≤ 32 := Real.sqrt_le_iff.mpr (by constructor <;> norm_num)
  have hl := mul_le_mul_of_nonneg_right (speed_bounds μ).2.2 (Nat.cast_nonneg w)
  have he : Real.exp (-((windowSize μ*w)^2)/2) ≤ tiny μ w := by
    rw [tiny,Real.exp_le_exp]
    nlinarith
  exact ((h.num (Real.sqrt_nonneg _) hi).mul
    (h.error (Real.exp_pos _).le he)).relax (by decide) (by norm_num)

theorem Base.small_bound (h : Base μ n w Z) (he : Z^40*tiny μ w ≤ 1)
    (hp : 0 < p) (hp' : p ≤ Z) (hx : Bound Z (tiny μ w) j 1 x) (hj : j ≤ 36) :
    x ≤ trial p/8 := by
  have h₁ := h.num (by norm_num) (by norm_num : (8:ℝ) ≤ 32)
  have h₂ := h.base (by positivity) h.scale
  have h₃ := h.base hp.le hp'
  have ht := ((hx.mul h₁).mul (h₂.mul h₃.sq)).relax (by omega : j+1+(1+(1+1)) ≤ 40)
    (by norm_num : (1:ℝ) ≤ 1+0+(0+(0+0)))
  have hu := ht.le
  rw [Real.rpow_one] at hu
  rw [trial,le_div_iff₀ (by norm_num),le_div_iff₀ (by positivity)]
  exact hu.trans he

end Estimates

end Barrier.Multi


