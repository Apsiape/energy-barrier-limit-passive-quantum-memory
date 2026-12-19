import Barrier.BudgetPolynomial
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


def logarithmicWidth (μ : Micro) (q l : ℕ) := widthCoeff μ * degree q l

theorem recovery_scale (μ : Micro) (q l : ℕ) (C D : ℝ)
    (hc : logarithmicWidth μ q l ≤ c) :
    ∀ᶠ Y : ℝ in atTop, let w := ⌈c*Real.log Y⌉₊
      ∀ m : ℝ, momentCoeff μ*w ≤ m → ∀ n : ℕ, (n:ℝ) ≤ C*Y^q →
        ∃ b : ℝ, 10 ≤ b ∧ D*((n:ℝ)+1+w)^l ≤ b ∧ sizeBound μ n ≤ b ∧
          Budget μ n w (1/(2*m)) (34*b) (1020*b) (speed μ) := by
  have hc' : 0 < c := lt_of_lt_of_le (by
    have := widthCoeff_pos μ
    unfold logarithmicWidth degree
    positivity) hc
  have hr := (Real.tendsto_log_atTop.const_mul_atTop hc').eventually
    (eventually_ge_atTop (minimumWidth μ))
  have he := (isLittleO_log_rpow_atTop (show (0:ℝ)<1 by norm_num)).bound
    (by positivity : (0:ℝ)<(c+1)⁻¹)
  filter_upwards [volume_limits μ q l C D,hr,he,eventually_ge_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with Y hv hw hi hY hlog
  intro w m hm n hn
  have hl : 0 ≤ Real.log Y := zero_le_one.trans hlog
  have hu : (w:ℝ) ≤ Y := by
    simp only [Real.norm_eq_abs,Real.rpow_one,abs_of_nonneg hl,abs_of_nonneg (zero_le_one.trans hY)] at hi
    have := (le_inv_mul_iff₀ (by positivity : 0 < c+1)).mp hi
    unfold w
    linarith [Nat.ceil_lt_add_one (mul_nonneg hc'.le hl)]
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := hv n w hn hu
  have hlo : c*Real.log Y ≤ w := Nat.le_ceil _
  have h₇ : widthCoeff μ*Real.log (Y^degree q l) ≤ w := by
    rw [Real.log_pow,← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hc hl).trans hlo
  refine ⟨Y^degree q l/1020,by linarith,by linarith,by linarith,?_⟩
  exact logarithmic_budget h₁ h₂ h₃ (hw.trans hlo) h₇ hm (by linarith) (by linarith)

end Estimates

end Barrier.Multi


