import Barrier.NestedMargin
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

def degree (μ : Micro) (q : ℕ) := q + μ.D + 2

def width (μ : Micro) (q : ℕ) :=
  max (logarithmicWidth μ q (μ.D+1))
    (80*(degree μ q:ℝ)/Shell.Rate.rate μ)

theorem width_pos (μ : Micro) (q : ℕ) : 0 < width μ q := by
  have := Shell.Rate.rate_pos μ
  unfold width degree
  exact lt_of_lt_of_le (by positivity) (le_max_right _ _)

theorem absorb (hy : 1 ≤ Y) (hc : width μ q ≤ c) (hw : c*Real.log Y ≤ w) :
    (Y^degree μ q)^40 * common μ w 0 ≤ 1 := by
  have hr := Shell.Rate.rate_pos μ
  have hc' := (div_le_iff₀ hr).mp ((le_max_right _ _).trans hc)
  have hy' := zero_lt_one.trans_le hy
  have he := (mul_le_mul_of_nonneg_right hc' (Real.log_nonneg hy))
  have hz := mul_le_mul_of_nonneg_right hw hr.le
  rw [Shell.Rate.common,max_eq_left (Real.exp_pos _).le,← Real.exp_log (pow_pos (pow_pos hy' _) _),
    Real.log_pow,Real.log_pow,← Real.exp_add,Real.exp_le_one_iff]
  push_cast
  linarith only [he,hz]

theorem poly_size (hy : 1 ≤ Y) (hC : C ≤ Y) (hu : l+1 ≤ degree μ q)
    (hn : (n:ℝ) ≤ C * Y^l) : (n:ℝ) ≤ Y^degree μ q := by
  have hy' := zero_le_one.trans hy
  apply hn.trans
  apply (mul_le_mul_of_nonneg_right hC (pow_nonneg hy' l)).trans
  rw [← pow_succ']
  exact pow_le_pow_right₀ hy hu

theorem width_limits (μ : Micro) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ Y : ℝ in atTop, let w := ⌈c*Real.log Y⌉₊
      μ.r ≤ w ∧ (w:ℝ) ≤ Y := by
  have hr := (Real.tendsto_log_atTop.const_mul_atTop hc).eventually (eventually_ge_atTop μ.r)
  have he := (isLittleO_log_rpow_atTop (show (0:ℝ)<1 by norm_num)).bound
    (by positivity : (0:ℝ)<(c+1)⁻¹)
  filter_upwards [hr,he,eventually_ge_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with Y hw hi hY hlog
  have hl : 0 ≤ Real.log Y := zero_le_one.trans hlog
  refine ⟨hw.trans (Nat.le_ceil _),?_⟩
  simp only [Real.norm_eq_abs,Real.rpow_one,abs_of_nonneg hl,abs_of_nonneg (zero_le_one.trans hY)] at hi
  have := (le_inv_mul_iff₀ (by positivity : 0 < c+1)).mp hi
  linarith [Nat.ceil_lt_add_one (mul_nonneg hc.le hl)]

end Growth

end Barrier.Nested


