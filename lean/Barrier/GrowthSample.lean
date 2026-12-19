import Barrier.GrowthState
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

theorem cap_sample (P : Finset S) (hη : State η) (hp : η.PosDef) (he : ‖QIT.mlog η‖ ≤ b)
    (hw : W ∈ unitary (Alg d)) (hH : ‖QIT.mlog H‖ ≤ b) (ha : ‖QIT.mlog (averageOut P H)‖ ≤ b)
    (hq : Cap L (8*b)) (hf : Cap F (12*b)) (hz : RangeOK s z) :
    ‖sample P η W H L F s z‖ ≤ Real.exp (30*b) := by
  have h₁ : Cap (mpow (localState η W P) (-z)) (2*b) :=
    cap_power (local_log hη hp he hw P) (by rw [Complex.neg_re,abs_neg]; linarith [hz.real])
  have h₂ : Cap (mpow η (1+2*(s:ℂ)*z)) (2*b) := by
    apply cap_power he
    rw [show (1+2*(s:ℂ)*z).re = 1+2*s*z.re by simp [Complex.mul_re]]
    exact (abs_add_le _ _).trans (by rw [abs_one]; linarith [hz.scaled])
  have h₃ : Cap (petz P H z)ᴴ (2*b+2*b) := by
    rw [petz_adj]
    apply (cap_power ha _).mul (cap_power hH _)
    · rw [Complex.sub_re,Complex.one_re]
      exact (abs_sub _ _).trans (by rw [abs_one]; linarith [hz.real])
    · rw [Complex.sub_re,Complex.one_re]
      exact (abs_sub _ _).trans (by rw [abs_one]; linarith [hz.real])
  have ht := (((cap_unit (adj_unitary hw)).mul h₂).mul hq).average P
  have hh := cap_trace (((h₁.mul ht).mul h₃).mul hf) (card_bound hη hp he)
  exact hh.trans (Real.exp_le_exp.mpr (by linarith [norm_nonneg (QIT.mlog η)]))


end Barrier.Multi


