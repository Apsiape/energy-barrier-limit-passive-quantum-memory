import Barrier.BudgetLog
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


def degree (q l : ℕ) := (q+2)*(l+1)+2

theorem volume_limits (μ : Micro) (q l : ℕ) (C D : ℝ) :
    ∀ᶠ H : ℝ in atTop, ∀ n w : ℕ, (n:ℝ) ≤ C*H^q → (w:ℝ) ≤ H →
      let Z := H^degree q l
      minimumVolume μ ≤ Z ∧ (n:ℝ) ≤ Z ∧ (w:ℝ) ≤ Z ∧ 1020*10 ≤ Z ∧
      1020 * (D*((n:ℝ)+1+w)^l) ≤ Z ∧ 1020 * sizeBound μ n ≤ Z := by
  filter_upwards [eventually_ge_atTop (minimumVolume μ),eventually_ge_atTop (1020*10:ℝ),
    eventually_ge_atTop (C+2),eventually_ge_atTop (1020*D),
    eventually_ge_atTop (1020*(μ.z:ℝ)*(uniformBounds μ).J₀)]
    with H h₁ h₂ h₃ h₄ h₅
  intro n w hn hw Z
  have hu : 1 ≤ H := by linarith
  have h₀ : 0 ≤ H := by linarith
  have hz : H ≤ Z := le_self_pow₀ hu (by unfold degree; omega)
  have hi : (n:ℝ)+1+w ≤ H^(q+2) := by
    have ha := le_self_pow₀ hu (show q+1 ≠ 0 by omega)
    have hb : (n:ℝ) ≤ H^(q+1) := by
      rw [pow_succ,mul_comm]
      exact hn.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    rw [pow_succ]
    nlinarith [mul_le_mul_of_nonneg_left (by linarith : 3 ≤ H) (pow_nonneg h₀ (q+1))]
  have hj : (n:ℝ) ≤ H^(q+2) := by linarith [Nat.cast_nonneg (α := ℝ) w]
  refine ⟨h₁.trans hz,hj.trans (pow_le_pow_right₀ hu ?_),hw.trans hz,h₂.trans hz,?_,?_⟩
  · unfold degree
    rw [Nat.mul_add,Nat.mul_one]
    omega
  · rw [← mul_assoc]
    calc
      _ ≤ H*(H^(q+2))^l := mul_le_mul h₄ (pow_le_pow_left₀ (by positivity) hi _) (by positivity) h₀
      _ ≤ Z := by
        rw [← pow_mul,mul_comm,← pow_succ]
        apply pow_le_pow_right₀ hu
        unfold degree
        rw [Nat.mul_add,Nat.mul_one]
        omega
  · calc
      _ = 1020*(μ.z:ℝ)*(uniformBounds μ).J₀*n := by unfold sizeBound; ring
      _ ≤ H*H^(q+2) := mul_le_mul h₅ hj (by positivity) h₀
      _ ≤ Z := by
        rw [mul_comm,← pow_succ]
        apply pow_le_pow_right₀ hu
        unfold degree
        rw [Nat.mul_add,Nat.mul_one]
        omega

end Estimates

end Barrier.Multi


