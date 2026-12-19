import Barrier.RankMixture

noncomputable section
open Matrix TwoD Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]

open Filter Topology SquareTrace
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

variable {C D E F : Type} [Fintype C] [Fintype D] [Fintype E] [Fintype F]
  [DecidableEq C] [DecidableEq D] [DecidableEq E] [DecidableEq F]



namespace SchmidtTrial

theorem spectral {ρ : Op A} (h : State ρ) :
    ∃ (p : A → ℝ) (X : A → Op A), (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧
      (∀ i, Pure (X i)) ∧ ∑ i, p i • X i = ρ := by
  obtain ⟨hh,hp,ht⟩ := h.density
  let U : Op A := hh.eigenvectorUnitary
  let v (i : A) (a : A) := U a i
  let φ (i : A) := vecMulVec (v i) (star (v i))
  refine ⟨hh.eigenvalues,φ,Houghton.eig_nonneg_of_psd hh hp,
    Houghton.sum_eig_of_trace hh ht,?_,?_⟩
  · intro i
    refine ⟨⟨posSemidef_vecMulVec_self_star _,?_⟩,v i,rfl⟩
    have hu : Uᴴ * U = 1 := Unitary.coe_star_mul_self hh.eigenvectorUnitary
    have he := congrArg (fun M : Op A => M i i) hu
    simp only [Matrix.mul_apply, conjTranspose_apply, one_apply_eq] at he
    change trace (vecMulVec (v i) (star (v i))) = 1
    rw [trace_vecMulVec, dotProduct_comm]
    exact he
  · refine Eq.trans ?_ (Houghton.herm_decomp hh).symm
    ext a b
    simp only [Matrix.sum_apply, Matrix.smul_apply, φ, v, vecMulVec_apply, Pi.star_apply,
      Matrix.mul_apply, star_eq_conjTranspose, conjTranspose_apply, Complex.real_smul]
    apply Finset.sum_congr rfl
    intro i _
    simp [U, diagonal_apply, mul_assoc, mul_comm]

theorem pure_pair {ρ : Op A} {σ : Op B} (h : Pure ρ) (g : Pure σ)
    {j : ℕ} (hj : 1 ≤ j) : ρ ⊗ₖ σ ∈ states A B j := by
  have he : dropR (ρ ⊗ₖ σ) = ρ := by
    ext a b
    simp only [dropR, of_apply, kroneckerMap_apply, ← Finset.mul_sum]
    change ρ a b * trace σ = ρ a b
    rw [g.1.2,mul_one]
  refine subset_convexHull ℝ _ ⟨⟨h.1.tensor g.1,?_⟩,?_⟩
  · obtain ⟨_,v,rfl⟩ := h
    obtain ⟨_,u,rfl⟩ := g
    refine ⟨fun i => v i.1 * u i.2,?_⟩
    ext a b
    simp only [kroneckerMap_apply,vecMulVec_apply,Pi.star_apply,star_mul]
    ring
  · rw [he]
    obtain ⟨_,v,rfl⟩ := h
    exact (rank_vecMulVec_le _ _).trans hj

theorem inclusion {j : ℕ} (hj : 1 ≤ j) : separableStates A B ⊆ states A B j := by
  refine convexHull_min ?_ (convex_convexHull ℝ _)
  rintro _ ⟨⟨ρ,σ⟩,⟨h,g⟩,rfl⟩
  obtain ⟨p,X,hp,hp',hx,he⟩ := spectral (ρ := ρ) h
  obtain ⟨q,Y,hq,hq',hy,hf⟩ := spectral (ρ := σ) g
  apply convexHull_min (Set.Subset.refl (states A B j)) (convex_convexHull ℝ _)
  refine mem_convexHull_of_exists_fintype (fun i : A × B => p i.1 * q i.2)
    (fun i => X i.1 ⊗ₖ Y i.2) (fun i => mul_nonneg (hp _) (hq _)) ?_ (fun i => pure_pair (hx i.1) (hy i.2) hj) ?_
  · simp only [Fintype.sum_prod_type, ← Finset.mul_sum,hq',mul_one,hp']
  · change _ = ρ ⊗ₖ σ
    rw [← he,← hf]
    ext a b
    simp only [Fintype.sum_prod_type, Matrix.sum_apply, Matrix.smul_apply, kroneckerMap_apply,
      Complex.real_smul, Complex.ofReal_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro k _
    ring

end SchmidtTrial
end Barrier


