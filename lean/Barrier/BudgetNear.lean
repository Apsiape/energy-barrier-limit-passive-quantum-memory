import Barrier.BudgetPremium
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


theorem Base.near_size (h : Base μ n w Z) :
    Bound Z (tiny μ w) 10 1 (nearError μ n w (speed μ)) := by
  have h₁ := h.num (by norm_num) (by norm_num : (1:ℝ) ≤ 32)
  have h₂ := h.num (by norm_num) (by norm_num : (2:ℝ) ≤ 32)
  have hd := (h₂.mul h.bill_size).relax (le_refl _) (by norm_num : (0:ℝ) ≤ 0+2)
  have ht := h.error h.pos.le le_rfl
  have hv : Real.sqrt (Real.exp (-((2*decay μ-speed μ)*w))) ≤ tiny μ w := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨h.pos.le,tiny_bound (by linarith [(speed_bounds μ).1]) _⟩
  have he := ht.smaller (Real.sqrt_nonneg _) hv
  have hq : Real.sqrt (Real.exp (speed μ*w)) * (2*bill μ n w) ≤ Z^8 * tiny μ w ^ (1:ℝ) := by
    have hu := (h₂.mul h.bill_size).le
    norm_num at hu
    rw [Real.rpow_one]
    apply (mul_le_mul_of_nonneg_left hu (Real.sqrt_nonneg _)).trans_eq
    rw [Real.sqrt_eq_rpow,← Real.exp_mul,mul_left_comm,tiny_sq,← Real.exp_add,tiny]
    ring_nf
  have hn : Bound Z (tiny μ w) 8 1 (Real.sqrt (Real.exp (speed μ*w)) * (2*bill μ n w)) :=
    ⟨h.toRange,mul_nonneg (Real.sqrt_nonneg _) hd.nn,hq⟩
  exact ((he.mul (h₁.add hd)).add hn).relax (by decide) (by norm_num)

end Estimates

end Barrier.Multi


