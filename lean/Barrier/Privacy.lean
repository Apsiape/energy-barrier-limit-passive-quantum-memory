import Barrier.Modulus

noncomputable section
open Matrix TwoD
open scoped Classical ComplexOrder MatrixOrder Kronecker
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

theorem variation_relabel (ρ σ : Op A) (e : B ≃ A) :
    variation (ρ.submatrix e e) (σ.submatrix e e) = variation ρ σ := by
  have hφ : Continuous (QIT.reindexHom e) :=
    LinearMap.continuous_of_finiteDimensional (QIT.reindexHom e).toLinearMap
  let X := ρ-σ
  have hh := (posSemidef_conjTranspose_mul_self X).isHermitian
  have ht := StarAlgHom.map_cfc (QIT.reindexHom e) Real.sqrt (Xᴴ * X)
    Real.continuous_sqrt.continuousOn hφ hh (hh.isSelfAdjoint.map _)
  rw [map_mul,← Matrix.star_eq_conjTranspose,map_star,Matrix.star_eq_conjTranspose] at ht
  have he : (QIT.reindexHom e) X = ρ.submatrix e e - σ.submatrix e e := map_sub _ _ _
  rw [he,Matrix.star_eq_conjTranspose] at ht
  rw [variation,variation,traceNorm,traceNorm,← ht]
  exact congrArg (fun z : ℂ => z.re / 2) (QIT.trace_submatrix_equiv' _ e)

theorem continuity_first {ρ σ : Op (A × B)} (h : State ρ) (g : State σ)
    (ht : variation ρ σ ≤ 1/16) :
    |(H ρ - H (dropL ρ)) - (H σ - H (dropL σ))| ≤
      omegaD (Fintype.card A) (1/16) := by
  have hu := conditional_continuity h.swapped g.swapped
  unfold conditional swap at hu
  rw [H_relabel h, H_relabel g, variation_relabel] at hu
  have := h.left.inhabited
  exact hu.trans (omegaD_mono (by exact_mod_cast (Fintype.card_pos (α := A)))
    (variation_nonneg h g) ht (by norm_num))

def flat (q : ℕ) : Op (Fin q) := (q : ℝ)⁻¹ • (1 : Op (Fin q))

theorem flat_state {q : ℕ} (hq : 0 < q) : State (flat q) := by
  refine ⟨(smul_nonneg (by positivity : 0 ≤ (q:ℝ)⁻¹) (zero_le_one : (0 : Op (Fin q)) ≤ 1)).posSemidef,?_⟩
  rw [flat, trace_smul, trace_one, Fintype.card_fin, Complex.real_smul, Complex.ofReal_inv,
    Complex.ofReal_natCast, inv_mul_cancel₀ (by exact_mod_cast hq.ne')]

theorem flat_entropy {q : ℕ} (hq : 0 < q) : H (flat q) = Real.log q := by
  have he : flat q = diagonal (fun _ => ((q:ℝ)⁻¹ : ℂ)) := by
    ext i j : 1
    by_cases hij : i = j <;> simp [flat,hij,Complex.real_smul]
  rw [H_of_roots (flat_state hq) (fun _ => (q:ℝ)⁻¹) (by rw [he, charpoly_diagonal,Complex.ofReal_inv])]
  simp [Real.negMulLog_eq_neg,Real.log_inv]
  field_simp

theorem product_right {ρ : Op A} (h : State ρ) (σ : Op B) :
    dropL (ρ ⊗ₖ σ) = σ := by
  ext i j : 1
  simp only [dropL,of_apply,kroneckerMap_apply,← Finset.sum_mul]
  change trace ρ * σ i j = _
  rw [h.2,one_mul]

theorem secrecy_entropy {q : ℕ} (hq : 0 < q) {ρ : Op (Fin q × B)} (h : State ρ)
    (ht : variation ρ (flat q ⊗ₖ dropL ρ) ≤ 1/16) :
    Real.log q - omegaD q (1/16) ≤ H ρ - H (dropL ρ) := by
  have hh := continuity_first h ((flat_state hq).tensor h.right) ht
  rw [Fintype.card_fin, product_right (flat_state hq), H_tensor (flat_state hq) h.right,
    flat_entropy hq] at hh
  linarith [(abs_le.mp hh).1]

theorem variation_common {ρ σ W : Op A} (h : State ρ) (g : State σ)
    (hp : (ρ-W).PosSemidef) (hq : (σ-W).PosSemidef) :
    variation ρ σ ≤ 1 - (trace W).re := by
  have ht := traceNorm_add_le hp.isHermitian hq.isHermitian.neg
  have he : traceNorm (-(σ-W)) = traceNorm (σ-W) := by rw [traceNorm,traceNorm,conjTranspose_neg,neg_mul_neg]
  rw [he, traceNorm_psd hp, traceNorm_psd hq, trace_sub,trace_sub,h.2,g.2,
    Complex.sub_re,Complex.one_re,show ρ-W + -(σ-W) = ρ-σ by abel] at ht
  rw [variation]
  linarith

end Barrier
