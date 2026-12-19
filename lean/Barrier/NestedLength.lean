import Barrier.NestedMoment
noncomputable section
open Matrix TwoD TwoD.B Set MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier.Nested
open Multi
open SquareTrace Schatten
set_option linter.unusedSectionVars false
variable {A B D : Type} [Fintype A] [Fintype B] [Fintype D]
  [DecidableEq A] [DecidableEq B] [DecidableEq D]
variable {ρ σ τ X Y T U V : Op A} {a b c u v s t p q r : ℝ}
variable {f g : ℝ → Op A}

open Block Propagation
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
variable {H η ξ : Alg d} {B₀ : Block.Circuit d} {m : ℝ} {k : ℕ}

open Thermal Thermal.Visible
open scoped ComplexConjugate
variable {I : Type} [Fintype I] {P Q R : Finset S} {z : ℂ}
variable {J K : I → Alg d} {W G L M N : Alg d}

open Example
variable {Φ Ψ : ChannelSpace d}

open Thermal.Band Schedule
variable {μ : Micro} {n w : ℕ} {loc : S → Point μ n} {periodic : Bool}
variable {ℓ : S → ℕ} {h : Interaction d} {F U D₀ : Finset S}

namespace Growth
open Shell.Rate Multi.Estimates
variable {Z u₀ C Y : ℝ} {q l j : ℕ}

def moment (μ : Micro) (w : ℕ) : ℕ := ⌈floorRate μ * (w:ℝ)^μ.D⌉₊

def length (q k : ℕ) (Y : ℝ) : ℕ :=
  ⌈((k:ℝ)+1)*Real.log (Y^(q+1))⌉₊

def widthTotal (μ : Micro) (q w : ℕ) (Y : ℝ) : ℕ :=
  length q (moment μ w) Y * (100*w)

theorem moment_le (μ : Micro) (hw : 1 ≤ (w:ℝ)) :
    (moment μ w:ℝ) ≤ (floorRate μ+1) * (w:ℝ)^μ.D := by
  have hc := floorRate_pos μ
  unfold moment
  linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ floorRate μ * (w:ℝ)^μ.D),
    one_le_pow₀ hw (n := μ.D)]

theorem large_enough (hh : Physical μ n periodic loc h R) (hy : 1 ≤ Y)
    (hC : C * sizeRate μ ≤ Y) (hn : (R.card:ℝ) ≤ C * Y^q) (hk : 1 < k) :
    4*(1/(2*(k:ℝ)))*‖centered h μ.β R‖ ≤ Y^(q+1) := by
  have hk' : 2 ≤ (k:ℝ) := by exact_mod_cast hk
  have h₁ : 4*(1/(2*(k:ℝ))) ≤ 1 := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith
  have h₂ : ‖centered h μ.β R‖ ≤ regionSize (uniformBounds μ) R := by
    apply (centered_norm hh.bounds.toBounded R).trans
    exact le_add_of_nonneg_right (by positivity)
  apply (mul_le_of_le_one_left (norm_nonneg _) h₁).trans
  rw [region_formula] at h₂
  apply h₂.trans
  apply (mul_le_mul_of_nonneg_right hn (sizeRate_nn μ)).trans
  rw [mul_right_comm,pow_succ']
  exact mul_le_mul_of_nonneg_right hC (pow_nonneg (zero_le_one.trans hy) _)

end Growth

end Barrier.Nested


