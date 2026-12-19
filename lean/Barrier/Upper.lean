import Barrier.Metric
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order

noncomputable section
open Matrix TwoD
open scoped Classical ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace Barrier
open SquareTrace
set_option linter.unusedSectionVars false
variable {A : Type} [Fintype A] [DecidableEq A]

/-- Common upper bound obtained by adding the two parts of the difference.
This gives a pair of equal-mass deficits also in the singular case. -/
theorem common_upper {ρ σ : Op A} (h : State ρ) (g : State σ) :
    ∃ G : Op A, ρ ≤ G ∧ σ ≤ G ∧ (trace (G-σ)).re = variation ρ σ ∧
      (trace (G-ρ)).re = variation ρ σ := by
  let p : ℝ → ℝ := fun t => max t 0
  let n : ℝ → ℝ := fun t => max (-t) 0
  let P := cfc p (ρ-σ)
  let N := cfc n (ρ-σ)
  have hh := h.1.isHermitian.sub g.1.isHermitian
  have hc (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ (ρ-σ)) :=
    (Matrix.finite_real_spectrum (A := ρ-σ)).continuousOn f
  have he : P-N = ρ-σ := by
    have he' : (fun x : ℝ => p x - n x) = id := by
      funext t
      simp only [p,n,id_eq]
      rcases le_total 0 t with ht|ht
      · rw [max_eq_left ht, max_eq_right (neg_nonpos.mpr ht), sub_zero]
      · rw [max_eq_right ht, max_eq_left (neg_nonneg.mpr ht), zero_sub, neg_neg]
    rw [show P-N = _ from (cfc_sub p n (ρ-σ) (hc _) (hc _)).symm, he',
      cfc_id ℝ _ hh.isSelfAdjoint]
  have hp : 0 ≤ P := cfc_nonneg (fun x _ => le_max_right _ _)
  have hn : 0 ≤ N := cfc_nonneg (fun x _ => le_max_right _ _)
  have hm : (trace P).re + (trace N).re = traceNorm (ρ-σ) := by
    unfold P N
    rw [Houghton.trace_cfc hh, Houghton.trace_cfc hh, Complex.re_sum, Complex.re_sum,
      ← Finset.sum_add_distrib, traceNorm_herm hh, hermTraceNorm]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Complex.ofReal_re,p,n]
    rcases le_total 0 (hh.eigenvalues i) with ht|ht
    · rw [max_eq_left ht, max_eq_right (neg_nonpos.mpr ht), add_zero, abs_of_nonneg ht]
    · rw [max_eq_right ht, max_eq_left (neg_nonneg.mpr ht), zero_add, abs_of_nonpos ht]
  have hz := congrArg (fun X => (trace X).re) he
  simp only [trace_sub, Complex.sub_re, h.2, g.2] at hz
  have hk : σ + P - ρ = N := by rw [← sub_eq_zero]; rw [show σ + P - ρ - N = P-N-(ρ-σ) by abel,he,sub_self]
  refine ⟨σ+P,sub_nonneg.mp (by rw [hk]; exact hn),le_add_of_nonneg_right hp,?_,?_⟩
  · rw [add_sub_cancel_left,variation]
    linarith
  · rw [hk,variation]
    linarith

theorem trace_mul_pos {A₁ A₂ : Op A} (h : 0 ≤ A₁) (g : 0 ≤ A₂) :
    0 ≤ (trace (A₁*A₂)).re := by
  obtain ⟨V,hv⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h
  rw [hv, Matrix.star_eq_conjTranspose, trace_mul_cycle, trace_mul_cycle]
  exact (Complex.nonneg_iff.mp (g.posSemidef.mul_mul_conjTranspose_same V).trace_nonneg).1

/-- A finite Douglas factor with no inverse needed on the null space. -/
theorem sqrt_factor {ρ G : Op A} (h : 0 ≤ ρ) (hg : ρ ≤ G) :
    ∃ D : Op A, ‖D‖ ≤ 1 ∧ CFC.sqrt G * D = CFC.sqrt ρ := by
  let W := fromCols (CFC.sqrt ρ) (CFC.sqrt (G-ρ))
  have hh : CFC.sqrt G * (CFC.sqrt G)ᴴ = W * Wᴴ := by
    unfold W
    rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromCols_mul_fromRows,
      sqrt_adj, sqrt_adj, sqrt_adj, CFC.sqrt_mul_sqrt_self _ (h.trans hg),
      CFC.sqrt_mul_sqrt_self _ h, CFC.sqrt_mul_sqrt_self _ (sub_nonneg.mpr hg),
      add_sub_cancel]
  obtain ⟨U,Y,hu,hx,_⟩ := gram_split hh
  let D : Op A := Matrix.of fun i j => U i (Sum.inl j)
  let T : Op A := Matrix.of fun i j => U i (Sum.inr j)
  have he : U = fromCols D T := by ext i (j|j) <;> rfl
  rw [he,conjTranspose_fromCols_eq_fromRows_conjTranspose,fromCols_mul_fromRows] at hu
  rw [he,mul_fromCols] at hx
  refine ⟨D,?_,(fromCols_inj hx).1⟩
  rw [← Matrix.l2_opNorm_conjTranspose]
  apply norm_of_gram _ _ zero_le_one
  rw [conjTranspose_conjTranspose,one_pow,one_smul]
  exact ((le_add_of_nonneg_right (posSemidef_self_mul_conjTranspose T).nonneg).trans
    (le_add_of_nonneg_right (posSemidef_self_mul_conjTranspose Y).nonneg)).trans_eq hu

/-- The coupling's distinguished vector. The marginal inequalities and the
overlap bound are simultaneous, even if either state is singular. -/
theorem coupling_vector {ρ σ : Op A} (h : State ρ) (g : State σ) :
    ∃ X D : Op A, X * Xᴴ ≤ ρ ∧ Xᴴ * X ≤ σ ∧ 1 - variation ρ σ ≤ overlap (CFC.sqrt σ) X ∧
      X = CFC.sqrt ρ * D ∧ ‖D‖ ≤ 1 := by
  obtain ⟨G,hg,hg',hm,_⟩ := common_upper h g
  obtain ⟨U,hu,he⟩ := sqrt_factor h.1.nonneg hg
  obtain ⟨V,hv,hf⟩ := sqrt_factor g.1.nonneg hg'
  have had : Uᴴ * CFC.sqrt G = CFC.sqrt ρ := by
    have ht := congrArg Matrix.conjTranspose he
    rw [conjTranspose_mul,sqrt_adj,sqrt_adj] at ht
    exact ht
  have heq : Uᴴ * CFC.sqrt σ = CFC.sqrt ρ * V := by
    rw [← hf, ← Matrix.mul_assoc,had]
  have bound (Y W : Op A) (hy : 0 ≤ Y) (hw : ‖W‖ ≤ 1) :
      CFC.sqrt Y * W * (CFC.sqrt Y * W)ᴴ ≤ Y := by
    have hW := gram_bound Wᴴ 1 (by rwa [Matrix.l2_opNorm_conjTranspose])
    rw [conjTranspose_conjTranspose,one_pow,one_smul] at hW
    have hh := amp_mono (CFC.sqrt Y) hW
    rw [Matrix.mul_one,sqrt_adj,CFC.sqrt_mul_sqrt_self _ hy] at hh
    rw [conjTranspose_mul,sqrt_adj]
    simpa only [Matrix.mul_assoc] using hh
  refine ⟨Uᴴ * CFC.sqrt σ, V,heq.symm ▸ bound ρ V h.1.nonneg hv,?_,?_,heq,hv⟩
  · have ht := bound σ U g.1.nonneg hu
    rw [conjTranspose_mul,sqrt_adj] at ht
    rw [conjTranspose_mul,sqrt_adj,conjTranspose_conjTranspose]
    exact ht
  · have hd := traceNorm_test (sub_nonneg.mpr hg').posSemidef.isHermitian
        (show ‖Uᴴ‖ ≤ 1 by rwa [Matrix.l2_opNorm_conjTranspose])
    rw [traceNorm_psd (sub_nonneg.mpr hg').posSemidef,hm,Matrix.sub_mul,trace_sub,Complex.sub_re] at hd
    have ht : 1 ≤ (trace (G * Uᴴ)).re := by
      have hs := trace_mul_pos (sub_nonneg.mpr (CFC.sqrt_le_sqrt _ _ hg)) (CFC.sqrt_nonneg ρ)
      rw [Matrix.sub_mul,CFC.sqrt_mul_sqrt_self _ h.1.nonneg,trace_sub,Complex.sub_re,h.2,
        Complex.one_re] at hs
      rw [trace_mul_comm, ← CFC.sqrt_mul_sqrt_self G (h.1.nonneg.trans hg),
        ← Matrix.mul_assoc,had,trace_mul_comm]
      exact sub_nonneg.mp hs
    rw [overlap,sqrt_adj, ← Matrix.mul_assoc,trace_mul_cycle,
      CFC.sqrt_mul_sqrt_self _ g.1.nonneg]
    linarith [le_abs_self ((trace (G * Uᴴ)).re - (trace (σ * Uᴴ)).re)]

theorem fidelity_lower {ρ σ : Op A} (h : State ρ) (g : State σ) :
    1 - variation ρ σ ≤ fidelity ρ σ := by
  obtain ⟨X,D,_,_,hd,hx,hn⟩ := coupling_vector h g
  rw [fidelity_symm]
  refine hd.trans ((traceNorm_dual _).2 ⟨D,hn,?_⟩)
  rw [overlap,sqrt_adj,hx,Matrix.mul_assoc]

theorem purified_le_variation_bound {ρ σ : Op A} (h : State ρ) (g : State σ) :
    purified ρ σ ≤ Real.sqrt (variation ρ σ * (2 - variation ρ σ)) := by
  apply Real.sqrt_le_sqrt
  have hh := pow_le_pow_left₀ (sub_nonneg.mpr (variation_le_one h g)) (fidelity_lower h g) 2
  linarith

end Barrier
