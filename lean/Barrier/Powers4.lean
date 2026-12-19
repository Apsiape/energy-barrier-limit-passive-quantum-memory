import Barrier.OrderSelection
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic

noncomputable section
open Matrix TwoD Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]

open scoped ComplexConjugate

/-- Exponential calculus adapted from Foundation/Strip of the square-tori project. -/
def flow (K : Op A) (z : ℂ) := NormedSpace.exp (z • K)

@[simp] theorem flow_zero (K : Op A) : flow K 0 = 1 := by
  simp [flow, NormedSpace.exp_zero]

theorem flow_add (K : Op A) (z w : ℂ) : flow K (z+w) = flow K z * flow K w := by
  unfold flow
  rw [add_smul]
  exact Matrix.exp_add_of_commute _ _ (((Commute.refl K).smul_left _).smul_right _)

theorem flow_neg (K : Op A) (z : ℂ) : flow (-K) z = flow K (-z) := by
  simp [flow]

theorem flow_adj {K : Op A} (h : K.IsHermitian) (z : ℂ) :
    (flow K z)ᴴ = flow K (conj z) := by
  rw [flow, ← Matrix.exp_conjTranspose,conjTranspose_smul,h.eq]
  rfl

theorem flow_unitary {K : Op A} (h : K.IsHermitian) {z : ℂ} (hz : z.re = 0) :
    flow K z ∈ unitary (Op A) := by
  have he : star (flow K z) = flow K (-z) := by
    rw [star_eq_conjTranspose,flow_adj h,show conj z = -z by apply Complex.ext <;> simp [hz]]
  exact ⟨by rw [he,← flow_add,neg_add_cancel,flow_zero],
    by rw [he,← flow_add,add_neg_cancel,flow_zero]⟩

theorem flow_map (φ : Op A →⋆ₐ[ℂ] Op B) (K : Op A) (z : ℂ) :
    flow (φ K) z = φ (flow K z) := by
  have hc : Continuous φ := LinearMap.continuous_of_finiteDimensional φ.toLinearMap
  rw [flow,flow,NormedSpace.map_exp_of_mem_ball (𝕂 := ℂ) φ hc _ (by rw [NormedSpace.expSeries_radius_eq_top]; exact edist_lt_top _ _),map_smul]

def mpow (ρ : Op A) := flow (QIT.mlog ρ)

theorem log_herm (ρ : Op A) : (QIT.mlog ρ).IsHermitian := QIT.isSelfAdjoint_mlog ρ

theorem mpow_one {ρ : Op A} (hp : ρ.PosDef) : mpow ρ 1 = ρ := by
  rw [mpow,flow,one_smul]
  exact CFC.exp_log ρ hp.isStrictlyPositive

theorem mpow_adj (ρ : Op A) (z : ℂ) : (mpow ρ z)ᴴ = mpow ρ (conj z) :=
  flow_adj (log_herm ρ) z

theorem mpow_add (ρ : Op A) (z w : ℂ) : mpow ρ (z+w) = mpow ρ z * mpow ρ w :=
  flow_add _ _ _

theorem edge_conj (t : ℝ) : conj (edgePoint t) + edgePoint t = 1 := by
  apply Complex.ext <;> norm_num [edgePoint]

theorem mpow_gram {ρ : Op A} (hp : ρ.PosDef) (t : ℝ) :
    (mpow ρ (edgePoint t))ᴴ * mpow ρ (edgePoint t) = ρ := by
  rw [mpow_adj,← mpow_add,edge_conj,mpow_one hp]

theorem mpow_gram' {ρ : Op A} (hp : ρ.PosDef) (t : ℝ) :
    mpow ρ (edgePoint t) * (mpow ρ (edgePoint t))ᴴ = ρ := by
  rw [mpow_adj,← mpow_add,add_comm,edge_conj,mpow_one hp]

theorem mpow_cancel {ρ : Op A} (hp : ρ.PosDef) (t : ℝ) :
    mpow ρ (-edgePoint t) * ρ * (mpow ρ (-edgePoint t))ᴴ = 1 := by
  rw [mpow_adj,show mpow ρ (-edgePoint t) * ρ = mpow ρ (-edgePoint t + 1) by
    rw [mpow_add,mpow_one hp],← mpow_add,map_neg,
    show -edgePoint t + 1 + -conj (edgePoint t) = 0 by
      linear_combination -edge_conj t, mpow,flow_zero]

theorem mpow_unit {ρ : Op A} (h : State ρ) (hp : ρ.PosDef) (t : ℝ) :
    hsSq (mpow ρ (edgePoint t)) = 1 := by rw [hsSq,mpow_gram hp,h.2,Complex.one_re]

theorem entropy_trace {ρ : Op A} (h : State ρ) :
    trace (ρ * QIT.mlog ρ) = -(H ρ : ℂ) := by
  rw [QIT.mlog,Houghton.trace_mul_cfc h.1.isHermitian,H_vN,Houghton.vN_eq h.1.isHermitian]
  simp [Houghton.ent, Complex.ofReal_sum,← Finset.sum_neg_distrib]

end Barrier


