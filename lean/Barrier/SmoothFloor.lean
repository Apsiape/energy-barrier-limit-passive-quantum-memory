import Barrier.SmoothCharge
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


def dose (b : ℝ) := Real.exp (-32*b)

theorem dose_le (hb : 0 ≤ b) : dose b ≤ 1 :=
  Real.exp_le_one_iff.mpr (by linarith)

theorem dose_charge (hb : 0 ≤ b) : 3*b*dose b ≤ 1 := by
  rw [dose,neg_mul,Real.exp_neg,← div_eq_mul_inv,div_le_one (Real.exp_pos _)]
  linarith [Real.add_one_le_exp (32*b)]

theorem dust_log (h : State ρ) (hb : 0 ≤ b) (hd : (Fintype.card A:ℝ) ≤ Real.exp b) :
    (dust ρ (dose b)).PosDef ∧ ‖QIT.mlog (dust ρ (dose b))‖ ≤ 33*b := by
  have := h.inhabited
  apply floor_log (dust_state h (Real.exp_pos _).le (dose_le hb)) (by positivity)
  rw [dust,white,smul_smul]
  apply le_add_of_nonneg_of_le (h.1.smul (sub_nonneg.mpr (dose_le hb))).nonneg
  apply smul_le_smul_of_nonneg_right _ zero_le_one
  rw [show -(33*b) = -32*b + -b by ring,Real.exp_add,Real.exp_neg b]
  exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) hd |>
    fun h => by simpa using h) (Real.exp_pos _).le


end Barrier.Multi


