import Barrier.StripReduction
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

def Cap (X : Op A) (b : ℝ) : Prop := ‖X‖ ≤ Real.exp b

theorem Cap.mul (h : Cap X a) (g : Cap Y b) : Cap (X*Y) (a+b) := by
  rw [Cap,Real.exp_add]
  exact (norm_mul_le _ _).trans (mul_le_mul h g (norm_nonneg _) (Real.exp_pos _).le)

theorem Cap.mono (h : Cap X a) (he : a ≤ b) : Cap X b :=
  le_trans h (Real.exp_le_exp.mpr he)

theorem cap_flow (hh : X.IsHermitian) (hb : ‖X‖ ≤ b) (hz : |z.re| ≤ 2) :
    Cap (flow X z) (2*b) := by
  have he := flow_add X z.re (z.im*Complex.I)
  rw [Complex.re_add_im] at he
  rw [Cap,he]
  apply (norm_mul_le _ _).trans
  apply (mul_le_of_le_one_right (norm_nonneg _)
    (unitary_bound (flow_unitary hh (by simp)))).trans
  have hs := hh.smul (show IsSelfAdjoint (z.re:ℂ) by simp [IsSelfAdjoint])
  apply (herm_exp_bound hs).trans
  rw [Real.exp_le_exp,norm_smul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul hz hb (norm_nonneg _) (by norm_num)

theorem cap_power (hh : ‖QIT.mlog X‖ ≤ b) (hz : |z.re| ≤ 2) :
    Cap (mpow X z) (2*b) := cap_flow (log_herm X) hh hz

theorem cap_unit (hu : X ∈ unitary (Op A)) : Cap X 0 := by
  rw [Cap,Real.exp_zero]
  exact unitary_bound hu

theorem Cap.average (h : Cap H b) (P : Finset S) : Cap (averageOut P H) b :=
  le_trans (avg_norm P H) h

theorem cap_trace (h : Cap X a) (he : (Fintype.card A:ℝ) ≤ Real.exp b) :
    ‖trace X‖ ≤ Real.exp (a+b) := by
  rw [Real.exp_add, mul_comm, trace]
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_sum (fun i _ => le_trans (entry_le X i i) h)).trans
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right he (Real.exp_pos _).le


end Barrier.Multi


