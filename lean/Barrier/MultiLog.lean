import Barrier.MultiInterval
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

open Thermal Thermal.Visible Thermal.Band
variable {μ : Micro} {L : ℕ} {periodic : Bool} {loc : S → Point μ L}
variable {R : Finset S} {ℓ : S → ℕ} {w : ℕ} {h : Interaction d}

theorem state_top (hs : State σ) : σ ≤ 1 := by
  have he := op_le_sn zero_lt_one σ
  rw [sn_one,traceNorm_psd hs.1,hs.2,Complex.one_re] at he
  simpa only [one_smul] using herm_order hs.1.isHermitian he

theorem log_floor (hp : σ.PosDef) (he : ‖QIT.mlog σ‖ ≤ b) :
    Real.exp (-b) • (1:Op A) ≤ σ := by
  have hh := (log_herm σ).isSelfAdjoint
  have hl : algebraMap ℝ (Op A) (Real.exp (-b)) ≤ cfc Real.exp (QIT.mlog σ) := by
    refine algebraMap_le_cfc _ _ _ (fun x hx => Real.exp_le_exp.mpr ?_) Real.continuous_exp.continuousOn hh
    have hn := (IsometricContinuousFunctionalCalculus.norm_spectrum_le (QIT.mlog σ) hx hh).trans he
    rw [Real.norm_eq_abs] at hn
    exact (abs_le.mp hn).1
  rw [Algebra.algebraMap_eq_smul_one,CFC.real_exp_eq_normedSpace_exp hh] at hl
  exact hl.trans_eq (CFC.exp_log σ hp.isStrictlyPositive)

theorem floor_log (hs : State σ) (hb : 0 ≤ b) (he : Real.exp (-b) • (1:Op A) ≤ σ) :
    σ.PosDef ∧ ‖QIT.mlog σ‖ ≤ b := by
  have := hs.inhabited
  have hi : IsStrictlyPositive (1:Op A) := PosDef.one.isStrictlyPositive
  have hp := (hi.smul (Real.exp_pos (-b))).of_le he
  have ha : σ ≤ Real.exp b • (1:Op A) :=
    (state_top hs).trans ((one_smul ℝ (1:Op A)).symm.le.trans
      (smul_le_smul_of_nonneg_right (Real.one_le_exp_iff.mpr hb) zero_le_one))
  have hd : (1:Op A) ≤ Real.exp b • σ := by
    have hu := smul_le_smul_of_nonneg_left he (Real.exp_pos b).le
    rwa [smul_smul,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_smul] at hu
  have hl := log_band hp hi hb ha hd
  rw [CFC.log_one,neg_zero,sub_zero,norm_neg] at hl
  exact ⟨hp.posDef,hl⟩

theorem Cover.log_bound {ν : Measure ℝ} [IsProbabilityMeasure ν] (h : Cover (mean η H s ν) ξ c) (hh : H.IsHermitian)
    (hp : η.PosDef) (he : ‖QIT.mlog η‖ ≤ b) (P : Finset S) :
    (averageOut P ξ).PosDef ∧ ‖QIT.mlog (averageOut P ξ)‖ ≤ b+Real.log 2 := by
  have hb := (norm_nonneg _).trans he
  have ht := h.floor (mean_floor (log_floor hp he) hh s)
  have he' : Real.exp (-(b+Real.log 2)) = Real.exp (-b)/2 := by
    rw [neg_add,Real.exp_add,Real.exp_neg (Real.log 2),Real.exp_log (by norm_num),div_eq_mul_inv]
  apply floor_log (avg_state _ h.density) (add_nonneg hb (Real.log_nonneg (by norm_num)))
  rw [he']
  exact avg_floor _ ht

end Barrier.Multi


