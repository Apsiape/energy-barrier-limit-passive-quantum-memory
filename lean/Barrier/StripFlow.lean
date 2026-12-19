import Barrier.Powers4

noncomputable section
open Matrix TwoD Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]

open SquareTrace

/-- Analytic families based at the identity, with the imaginary boundary
controlled by the operator norm. The derivative records their generator. -/
structure StripFlow (F : ℂ → Op A) (K : Op A) : Prop where
  holo : Differentiable ℂ F
  origin : F 0 = 1
  slope : HasDerivAt F K 0
  bound : ∃ b : ℝ, ∀ z : ℂ, z.re ∈ Icc (0:ℝ) (1/2) → ‖F z‖ ≤ b
  left : ∀ z : ℂ, z.re = 0 → ‖F z‖ ≤ 1

theorem StripFlow.mul {F G : ℂ → Op A} {K L : Op A}
    (h : StripFlow F K) (g : StripFlow G L) :
    StripFlow (fun z => F z * G z) (K+L) := by
  refine ⟨h.holo.mul g.holo, by simp [h.origin,g.origin],?_,?_,?_⟩
  · simpa only [h.origin,g.origin,Matrix.one_mul,Matrix.mul_one] using! h.slope.mul g.slope
  · obtain ⟨b,hb⟩ := h.bound
    obtain ⟨c,hc⟩ := g.bound
    exact ⟨b*c,fun z hz => (norm_mul_le _ _).trans
      (mul_le_mul (hb z hz) (hc z hz) (norm_nonneg _) ((norm_nonneg _).trans (hb z hz)))⟩
  · intro z hz
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (g.left z hz)).trans
      (h.left z hz))

theorem flow_strip [Nonempty A] {K : Op A} (h : K.IsHermitian) :
    StripFlow (flow K) K := by
  have hd : Differentiable ℂ (flow K) :=
    fun z => (hasDerivAt_exp_smul_const K z).differentiableAt
  have hl (z : ℂ) (hz : z.re = 0) : ‖flow K z‖ ≤ 1 :=
    (CStarRing.norm_of_mem_unitary (flow_unitary h hz)).le
  refine ⟨hd,flow_zero _,?_,?_,hl⟩
  · simpa [flow,NormedSpace.exp_zero] using! hasDerivAt_exp_smul_const K (0:ℂ)
  · have hc := hd.continuous.comp Complex.continuous_ofReal
    obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hc.continuousOn (s := Icc (0:ℝ) (1/2)))
    refine ⟨C,fun z hz => ?_⟩
    have he := flow_add K z.re (z.im * Complex.I)
    rw [Complex.re_add_im] at he
    rw [he]
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
      (hl _ (by simp))).trans (hC z.re hz))

theorem State.trace_test {ρ : Op A} (h : State ρ) (X : Op A) :
    ‖trace (ρ * X)‖ ≤ ‖X‖ := by
  let U := h.1.isHermitian.eigenvectorUnitary
  have hr (M : Op A) : trace (rotate U M) = trace M := by
    rw [rotate, Unitary.conjStarAlgAut_star_apply, trace_mul_comm _ (U : Op A),
      ← Matrix.mul_assoc, show (U : Op A) * star (U : Op A) = 1 from U.property.2, one_mul]
  rw [← hr, map_mul, rotate_diag h.1.isHermitian]
  simp only [trace,diag_apply,realDiag,diagonal_mul]
  refine (norm_sum_le _ _).trans ?_
  have he := Houghton.sum_eig_of_trace h.1.isHermitian h.2
  calc
    _ ≤ ∑ i, h.1.isHermitian.eigenvalues i * ‖X‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (h.1.eigenvalues_nonneg i)]
      exact mul_le_mul_of_nonneg_left ((entry_le _ _ _).trans_eq (rotate_norm U X))
        (h.1.eigenvalues_nonneg i)
    _ = ‖X‖ := by rw [← Finset.sum_mul, he,one_mul]

def trCLM (A : Type) [Fintype A] : Op A →L[ℂ] ℂ :=
  (traceLinearMap A ℂ ℂ).toContinuousLinearMap

def orderFn (ρ K L M : Op A) (z : ℂ) :=
  trace (ρ * (flow (-QIT.mlog ρ) z * (flow K z * flow L z * flow M z)))

theorem order_trace {ρ K L M : Op A} (h : State ρ) (hp : ρ.PosDef)
    (hk : K.IsHermitian) (hl : L.IsHermitian) (hm : M.IsHermitian)
    {x : ℝ} (hs : trace (ρ * (-QIT.mlog ρ + (K+L+M))) = -(x:ℂ))
    (hn : ∀ t, hsSq (flow K (edgePoint t) * flow L (edgePoint t) * flow M (edgePoint t)) = 1) :
    OrderTrace (fun t => mpow ρ (edgePoint t))
      (fun t => flow K (edgePoint t) * flow L (edgePoint t) * flow M (edgePoint t))
      x (orderFn ρ K L M) := by
  let := h.inhabited
  have g := (flow_strip (log_herm ρ).neg).mul
    (((flow_strip hk).mul (flow_strip hl)).mul (flow_strip hm))
  refine ⟨?_,?_,?_,?_,?_,hn,?_⟩
  · exact (trCLM A).differentiable.comp (g.holo.const_mul ρ)
  · simp [orderFn,h.2]
  · rw [← hs]
    exact (trCLM A).hasFDerivAt.comp_hasDerivAt 0 (g.slope.const_mul ρ)
  · obtain ⟨b,hb⟩ := g.bound
    exact ⟨b, fun z hz => (h.trace_test _).trans (hb z hz)⟩
  · exact fun z hz => (h.trace_test _).trans (g.left z hz)
  · intro t
    have he : ρ * flow (-QIT.mlog ρ) (edgePoint t) = (mpow ρ (edgePoint t))ᴴ := by
      rw [flow_neg,mpow_adj,eq_sub_iff_add_eq.mpr (edge_conj t),sub_eq_add_neg,
        mpow_add,mpow_one hp]
      rfl
    rw [orderFn,← Matrix.mul_assoc,he]

end Barrier


