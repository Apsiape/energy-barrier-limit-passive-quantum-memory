import Barrier.Upper
import Mathlib.Analysis.Matrix.PosDef

noncomputable section
open Matrix TwoD
open scoped Classical ComplexOrder MatrixOrder Kronecker
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

theorem deficit_pair {P : Op A} {Q : Op B} (hp : P.PosSemidef) (hq : Q.PosSemidef)
    (he : trace P = trace Q) :
    ∃ W : Op (A × B), W.PosSemidef ∧ dropR W = P ∧ dropL W = Q := by
  let t := (trace P).re
  have ht : 0 ≤ t := (Complex.nonneg_iff.mp hp.trace_nonneg).1
  have hz : trace P = (t : ℂ) := by
    apply Complex.ext
    · rfl
    · exact (Complex.nonneg_iff.mp hp.trace_nonneg).2.symm
  by_cases h : t = 0
  · have h0 : trace P = 0 := by rw [hz,h,Complex.ofReal_zero]
    rw [hp.trace_eq_zero_iff.mp h0, hq.trace_eq_zero_iff.mp (he.symm.trans h0)]
    exact ⟨0, PosSemidef.zero, by ext; simp [dropR], by ext; simp [dropL]⟩
  have er : dropR (P ⊗ₖ Q) = t • P := by
    ext i j : 1
    simp only [dropR,of_apply, kroneckerMap_apply, ← Finset.mul_sum,
      Matrix.smul_apply, Complex.real_smul]
    change P i j * trace Q = _
    rw [← he,hz,mul_comm]
  have el : dropL (P ⊗ₖ Q) = t • Q := by
    ext i j : 1
    simp only [dropL,of_apply,kroneckerMap_apply, ← Finset.sum_mul,
      Matrix.smul_apply,Complex.real_smul]
    change trace P * Q i j = _
    rw [hz]
  refine ⟨t⁻¹ • (P ⊗ₖ Q),(smul_nonneg (inv_nonneg.mpr ht) (hp.kronecker hq).nonneg).posSemidef,?_,?_⟩
  · rw [show dropR (t⁻¹ • (P ⊗ₖ Q)) = t⁻¹ • dropR (P ⊗ₖ Q) from QIT.ptrR_rsmul _ _,
      er, inv_smul_smul₀ h]
  · rw [show dropL (t⁻¹ • (P ⊗ₖ Q)) = t⁻¹ • dropL (P ⊗ₖ Q) from QIT.ptrL_rsmul _ _,
      el, inv_smul_smul₀ h]

theorem doubled_overlap {X Y : Matrix A B ℂ} {W : Op (A × B)}
    (hp : State (doubled Y)) (hs : State (doubled X + W)) (hw : W.PosSemidef) :
    overlap Y X ≤ fidelity (doubled Y) (doubled X + W) := by
  let col (V : Matrix A B ℂ) : Matrix (A × B) Unit ℂ := Matrix.of fun i _ => vectorize V i
  have hc (V : Matrix A B ℂ) : col V * (col V)ᴴ = doubled V := by
    ext i j : 1
    simp [doubled, col, Matrix.mul_apply, vecMulVec_apply]
  let L := fromCols (col Y) (0 : Op (A × B))
  let R := fromCols (col X) (CFC.sqrt W)
  have hl : L * Lᴴ = doubled Y := by
    rw [conjTranspose_fromCols_eq_fromRows_conjTranspose,fromCols_mul_fromRows,
      hc,Matrix.zero_mul,add_zero]
  have hr : R * Rᴴ = doubled X + W := by
    rw [conjTranspose_fromCols_eq_fromRows_conjTranspose,fromCols_mul_fromRows,
      hc,sqrt_adj,CFC.sqrt_mul_sqrt_self _ hw.nonneg]
  have he : overlap L R = overlap Y X := by
    rw [overlap,trace_mul_comm,conjTranspose_fromCols_eq_fromRows_conjTranspose,
      fromCols_mul_fromRows,conjTranspose_zero,Matrix.mul_zero,add_zero,overlap,
      trace_mul_comm Yᴴ]
    simp [col,vectorize,trace,Fintype.sum_prod_type,Matrix.mul_apply]
  exact he ▸ overlap_le hp hs hl hr

theorem State.canonical_pure {ρ : Op A} (h : State ρ) : Pure (doubled (CFC.sqrt ρ)) := by
  refine ⟨⟨posSemidef_vecMulVec_self_star _,?_⟩,_,rfl⟩
  have he : dropR (doubled (CFC.sqrt ρ)) = ρ := by
    rw [doubled_live,sqrt_adj,CFC.sqrt_mul_sqrt_self _ h.1.nonneg]
  exact (QIT.trace_ptrR _).symm.trans ((congrArg trace he).trans h.2)

/-- Coupling in the common-factor argument. It preserves the other marginal
exactly and controls the trace distance to the square-root purification. -/
theorem coupling {ρ σ : Op A} (h : State ρ) (g : State σ) :
    ∃ ω : Op (A × A), State ω ∧ dropR ω = ρ ∧ dropL ω = σᵀ ∧
      variation ω (doubled (CFC.sqrt σ)) ≤ Real.sqrt (variation ρ σ * (2-variation ρ σ)) := by
  obtain ⟨X,_,hl,hr,ho,_,_⟩ := coupling_vector h g
  have he : trace (ρ-X*Xᴴ) = trace (σ-Xᴴ*X)ᵀ := by
    rw [trace_transpose,trace_sub,trace_sub,h.2,g.2,trace_mul_comm]
  obtain ⟨W,hw,hw₁,hw₂⟩ := deficit_pair (sub_nonneg.mpr hl).posSemidef
    (sub_nonneg.mpr hr).posSemidef.transpose he
  have hd : dropR (doubled X + W) = ρ := by
    rw [show dropR (doubled X + W) = dropR (doubled X) + dropR W from QIT.ptrR_add _ _,
      hw₁,doubled_live,add_sub_cancel]
  have hf : dropL (doubled X + W) = σᵀ := by
    rw [show dropL (doubled X + W) = dropL (doubled X) + dropL W from QIT.ptrL_add _ _,
      hw₂,doubled_primed,transpose_sub,add_sub_cancel]
  have hs : State (doubled X + W) :=
    ⟨(posSemidef_vecMulVec_self_star _).add hw,
      (QIT.trace_ptrR _).symm.trans ((congrArg trace hd).trans h.2)⟩
  have hp := g.canonical_pure.1
  refine ⟨_,hs,hd,hf,(variation_le_purified hs hp).trans ?_⟩
  rw [purified_symm]
  apply Real.sqrt_le_sqrt
  have ht := pow_le_pow_left₀ (sub_nonneg.mpr (variation_le_one h g))
    (ho.trans (doubled_overlap hp hs hw)) 2
  linarith

end Barrier
