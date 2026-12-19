import Barrier.SmoothOrder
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

variable {δ : ℝ}


theorem perturbation_small (hb : 10 ≤ b) (hp : 1 ≤ p) (_hp' : p ≤ 2)
    (hd : a ≤ Real.exp b) (ht : -b/2-8 ≤ t) :
    Real.exp (-23*b)^(p/2)*a ≤ Real.exp t ^ p := by
  apply (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ Real.exp (-23*b)^(p/2))).trans
  rw [← Real.exp_mul,← Real.exp_add,← Real.exp_mul,Real.exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_right ht (by linarith : 0 ≤ p)]

theorem absorb (hb : 10 ≤ b) (hp : 1 ≤ p) (hp' : p ≤ 2)
    (hd : a ≤ Real.exp b) (ht : -b/2-8 ≤ t)
    (h : u^p ≤ v^p + Real.exp (-23*b)^(p/2)*a) (hn : 0 ≤ v)
    (hu : Real.exp (t+1) < u) : Real.exp t < v := by
  have he := perturbation_small hb hp hp' hd ht
  have h₂ : 2 ≤ (2:ℝ)^p := Real.self_le_rpow_of_one_le (by norm_num) hp
  have hh : 2*Real.exp t < u := by
    rw [Real.exp_add,mul_comm] at hu
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp 1])
      (Real.exp_pos t).le) hu
  by_contra! hv
  have hx := Real.rpow_lt_rpow (by positivity) hh (by linarith : 0 < p)
  rw [Real.mul_rpow (by norm_num) (Real.exp_pos t).le] at hx
  nlinarith only [he,h,hx,Real.rpow_le_rpow hn hv (by linarith : 0 ≤ p),
    mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ Real.exp t ^ p)]


end Barrier.Multi


