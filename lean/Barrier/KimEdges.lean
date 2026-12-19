import Barrier.KimSlope

noncomputable section
open Matrix TwoD Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]

open scoped ComplexConjugate
open SquareTrace
namespace Kim
variable {ρ : Op (A × S × B)}


open Example

theorem cs (X Y : Op A) : ‖trace (X*Y)‖ ≤ hs X * hs Y := by
  have he : inner ℂ (vecHS Xᴴ) (vecHS Y) = trace (X*Y) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fintype.sum_prod_type,Finset.sum_comm]
    have hv (T : Op A) (i j : A) : vecHS T (i,j) = T i j := rfl
    simp [hv,trace,Matrix.mul_apply,mul_comm]
  rw [← he]
  simpa only [vecHS_norm,hs_adj] using norm_inner_le_norm (𝕜 := ℂ) (vecHS Xᴴ) (vecHS Y)

theorem hs_test {X : Op A} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ D : Op A, ‖trace (X*D)‖ ≤ c*hs D) : hs X ≤ c := by
  have he := (Complex.re_le_norm _).trans (h Xᴴ)
  rw [hs_adj,trace_mul_comm] at he
  change hsSq X ≤ _ at he
  rw [← hs_sq] at he
  nlinarith

theorem test_right (h : State ρ) (hp : ρ.PosDef) (z : ℂ) (hz : z.re = 1/2) :
    ‖test ρ z‖ ≤ 1 := by
  have e : 1-z = edgePoint (-z.im) := by apply Complex.ext <;> simp [edgePoint,hz]; ring
  have e' : z = edgePoint z.im := by exact Complex.ext hz rfl
  have hh : hsSq (combined ρ (1-z)) = 1 := by
    rw [e,combined,forward_flow,forward_norm h hp]
  have hg : hsSq (mpow ρ z) = 1 := by rw [e',mpow_unit h hp]
  apply (cs _ _).trans
  simp [hs,hh,hg]

theorem shift_bound [Nonempty A] {K : Op A} (h : K.IsHermitian) :
    ∃ b : ℝ, ∀ z : ℂ, z.re ∈ Icc (0:ℝ) (1/2) → ‖flow K (1-z)‖ ≤ b := by
  obtain ⟨b,hb⟩ := (flow_strip h.neg).bound
  refine ⟨‖flow K 1‖*b,fun z hz => ?_⟩
  rw [sub_eq_add_neg,flow_add,← flow_neg]
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hb z hz) (norm_nonneg _))

theorem test_analytic (h : State ρ) : Differentiable ℂ (test ρ) ∧
    ∃ b : ℝ, ∀ z : ℂ, z.re ∈ Icc (0:ℝ) (1/2) → ‖test ρ z‖ ≤ b := by
  have := h.inhabited
  have H : (logAS ρ).IsHermitian := (log_herm _).isSelfAdjoint.map (onAS B)
  have G : (logSB ρ).IsHermitian := (log_herm _).isSelfAdjoint.map (onSB A)
  have I : (minusLogS ρ).IsHermitian := ((log_herm _).isSelfAdjoint.map (onS A B)).neg
  have hf := ((flow_strip G).mul (flow_strip I)).mul (flow_strip H)
  have hg := flow_strip (log_herm ρ)
  have hd : Differentiable ℂ (combined ρ) := hf.holo
  refine ⟨(trCLM _).differentiable.comp
    ((hd.comp ((differentiable_id.const_sub (1:ℂ)))).mul hg.holo),?_⟩
  obtain ⟨b,hb⟩ := shift_bound H
  obtain ⟨c,hc⟩ := shift_bound G
  obtain ⟨d,hd'⟩ := shift_bound I
  obtain ⟨e,he⟩ := hg.bound
  refine ⟨‖trCLM (A × S × B)‖*(c*d*b*e),fun z hz => ?_⟩
  apply ((trCLM _).le_opNorm (combined ρ (1-z)*mpow ρ z)).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have h₁ := (norm_mul_le _ _).trans (mul_le_mul (hc z hz) (hd' z hz) (norm_nonneg _)
    ((norm_nonneg _).trans (hc z hz)))
  have h₂ := (norm_mul_le _ _).trans (mul_le_mul h₁ (hb z hz) (norm_nonneg _)
    ((norm_nonneg _).trans h₁))
  exact (norm_mul_le _ _).trans (mul_le_mul h₂ (he z hz) (norm_nonneg _)
    ((norm_nonneg _).trans h₂))

end Kim
end Barrier

