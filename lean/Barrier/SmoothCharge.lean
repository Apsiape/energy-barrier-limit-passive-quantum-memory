import Barrier.SmoothInput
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


theorem relative_eq (h : State ρ) (σ : Op A) :
    QIT.relEnt ρ σ = -Barrier.H ρ - (reading ρ (QIT.mlog σ)).re := by
  rw [QIT.relEnt,Matrix.mul_sub,trace_sub,Complex.sub_re,H_vN,
    Houghton.vN_eq_trace h.1.isHermitian,neg_neg]
  rfl

theorem reading_bound (h : State ρ) (hσ : ‖QIT.mlog σ‖ ≤ b) :
    |(reading ρ (QIT.mlog σ)).re| ≤ b :=
  (Complex.abs_re_le_norm _).trans ((h.trace_test _).trans hσ)

theorem relative_le (h : State ρ) (hσ : ‖QIT.mlog σ‖ ≤ b) :
    QIT.relEnt ρ σ ≤ b := by
  rw [relative_eq h]
  linarith [h.entropy_nonneg,(abs_le.mp (reading_bound h hσ)).1]

theorem dust_charge (h : State ρ) (hσ : ‖QIT.mlog σ‖ ≤ b)
    (hd : (Fintype.card A:ℝ) ≤ Real.exp b)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) :
    QIT.relEnt (dust ρ δ) σ ≤ QIT.relEnt ρ σ + 3*b*δ := by
  have := h.inhabited
  have h₁ := abs_le.mp (reading_bound h hσ)
  have h₂ := abs_le.mp (reading_bound (white_state A) hσ)
  have h₃ : Barrier.H ρ ≤ b :=
    h.entropy_dim.trans ((Real.log_le_iff_le_exp (by positivity)).mpr hd)
  rw [relative_eq (dust_state h hδ hδ'),relative_eq h]
  have he : (reading (dust ρ δ) (QIT.mlog σ)).re =
      (1-δ)*(reading ρ (QIT.mlog σ)).re + δ*(reading (white A) (QIT.mlog σ)).re := by
    rw [reading,dust,Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,trace_add,trace_smul,
      trace_smul,Complex.real_smul,Complex.real_smul,Complex.add_re,Complex.re_ofReal_mul,
      Complex.re_ofReal_mul]
    rfl
  rw [he]
  nlinarith [dust_entropy h hδ hδ',h₁.2,h₂.1]


end Barrier.Multi


