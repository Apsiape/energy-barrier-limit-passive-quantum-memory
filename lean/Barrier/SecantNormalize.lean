import Barrier.SecantAdjacent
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

theorem log_pair (h : State ρ) (hp : ρ.PosDef) (hσ : State σ) (hs : σ.PosDef) :
    (trace (ρ * (QIT.mlog σ - QIT.mlog ρ))).re ≤ 0 := by
  have ht := pair_entropy h hp (log_herm σ) (show (0:Op A).IsHermitian by simp) (by
    rw [NormedSpace.exp_zero,Matrix.mul_one,show NormedSpace.exp (QIT.mlog σ) = σ from
      CFC.exp_log σ hs.isStrictlyPositive,hσ.2,Complex.one_re])
  rwa [add_zero,neg_add_eq_sub] at ht

theorem scalar_shift (h : State ρ) (hp : ρ.PosDef) (hσ : State σ) (hs : σ.PosDef)
    (he : QIT.mlog σ = a • (1:Op A) + T) (hn : ‖QIT.mlog ρ - T‖ ≤ b) : |a| ≤ b := by
  have hu (τ : Op A) (hτ : State τ) :
      |(trace (τ * (QIT.mlog ρ - T))).re| ≤ b :=
    (Complex.abs_re_le_norm _).trans ((hτ.trace_test _).trans hn)
  have h₁ := log_pair h hp hσ hs
  have h₂ := log_pair hσ hs h hp
  rw [he,add_sub_assoc,← neg_sub,Matrix.mul_add,Matrix.mul_neg,Matrix.mul_smul,Matrix.mul_one,
    trace_add,trace_neg,trace_smul,h.2,Complex.real_smul,mul_one,Complex.add_re,
    Complex.neg_re,Complex.ofReal_re] at h₁
  rw [he,add_comm (a • _),← sub_sub,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,
    trace_sub,trace_smul,hσ.2,Complex.real_smul,mul_one,Complex.sub_re,Complex.ofReal_re] at h₂
  exact abs_le.mpr ⟨(abs_le.mp (hu _ hσ)).1.trans (sub_nonpos.mp h₂),by
    linarith only [h₁,(abs_le.mp (hu _ h)).2]⟩

theorem normalize_log (h : State ρ) (hp : ρ.PosDef) (ht : T.IsHermitian)
    (hn : ‖QIT.mlog ρ - T‖ ≤ b) :
    ∃ (σ : Op A) (a : ℝ), State σ ∧ σ.PosDef ∧ QIT.mlog σ = a • (1:Op A) + T ∧
      ‖QIT.mlog ρ - QIT.mlog σ‖ ≤ 2*b := by
  have := h.inhabited
  obtain ⟨hσ,hσ'⟩ := gibbs_faithful ht.neg
  have he := Kim.gibbs_log ht.neg
  rw [neg_neg] at he
  refine ⟨_,_,hσ,hσ'.posDef,he,?_⟩
  have hu := scalar_shift h hp hσ hσ'.posDef he hn
  rw [he,add_comm (_ • _),← sub_sub]
  apply (norm_sub_le _ _).trans
  rw [norm_smul,Real.norm_eq_abs,norm_one,mul_one,two_mul]
  exact add_le_add hn hu

end Barrier.Nested


