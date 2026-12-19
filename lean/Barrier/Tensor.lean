import Barrier.Powers
import Mathlib.Analysis.Subadditive

noncomputable section
open Matrix TwoD Polynomial Filter Topology
open scoped Classical ComplexOrder Kronecker MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]

theorem State.tensor {ρ : Op A} {σ : Op B} (h : State ρ) (g : State σ) :
    State (ρ ⊗ₖ σ) :=
  ⟨h.1.kronecker g.1, by rw [trace_kronecker, h.2, g.2, one_mul]⟩

theorem H_of_roots {ρ : Op A} (h : State ρ) (u : A → ℝ)
    (hu : ρ.charpoly = ∏ i, (X - Polynomial.C (u i : ℂ))) :
    H ρ = ∑ i, Real.negMulLog (u i) := by
  have he : ρ.charpoly.roots = Multiset.map (fun i => (u i : ℂ)) Finset.univ.val := by
    rw [hu, Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  rw [h.1.isHermitian.roots_charpoly_eq_eigenvalues] at he
  have hs := congrArg (fun v : Multiset ℂ => (v.map (fun z => Real.negMulLog z.re)).sum) he
  rw [H_vN, Houghton.vN_eq h.1.isHermitian]
  rw [Multiset.map_map, Multiset.map_map] at hs
  simp only [Real.negMulLog_eq_neg, Houghton.ent] at hs ⊢
  exact hs

theorem H_tensor {ρ : Op A} {σ : Op B} (h : State ρ) (g : State σ) :
    H (ρ ⊗ₖ σ) = H ρ + H σ := by
  let u := h.1.isHermitian.eigenvalues
  let v := g.1.isHermitian.eigenvalues
  have su : ∑ i, u i = 1 := Houghton.sum_eig_of_trace _ h.2
  have sv : ∑ i, v i = 1 := Houghton.sum_eig_of_trace _ g.2
  have hu : H ρ = ∑ i, Real.negMulLog (u i) := H_of_roots h u h.1.isHermitian.charpoly_eq
  have hv : H σ = ∑ i, Real.negMulLog (v i) := H_of_roots g v g.1.isHermitian.charpoly_eq
  have he : (ρ ⊗ₖ σ).charpoly = ∏ i : A × B, (X - Polynomial.C ((u i.1 * v i.2 : ℝ) : ℂ)) := by
    conv_lhs =>
      rw [Houghton.herm_decomp h.1.isHermitian, Houghton.herm_decomp g.1.isHermitian,
        mul_kronecker_mul, mul_kronecker_mul, charpoly_mul_comm, ← Matrix.mul_assoc,
        ← mul_kronecker_mul, Unitary.coe_star_mul_self, Unitary.coe_star_mul_self,
        one_kronecker_one, Matrix.one_mul, diagonal_kronecker_diagonal, charpoly_diagonal]
    simp [u, v]
  rw [H_of_roots (h.tensor g) (fun i => u i.1 * v i.2) he, hu, hv, Fintype.sum_prod_type]
  have hrow (i : A) : (∑ j, Real.negMulLog (u i * v j)) =
      Real.negMulLog (u i) + u i * ∑ j, Real.negMulLog (v j) := by
    simp only [Real.negMulLog_mul, Finset.sum_add_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, sv, one_mul]
  simp only [hrow, Finset.sum_add_distrib, ← Finset.sum_mul, su, one_mul]

/-- Group the two left registers and the two right registers. -/
def paired (ρ : Op (A × B)) (σ : Op (C × D)) : Op ((A × C) × B × D) :=
  (ρ ⊗ₖ σ).submatrix (Equiv.prodProdProdComm A C B D) (Equiv.prodProdProdComm A C B D)

theorem State.paired_state {ρ : Op (A × B)} {σ : Op (C × D)} (h : State ρ) (g : State σ) :
    State (paired ρ σ) := (h.tensor g).relabel (Equiv.prodProdProdComm A C B D)

theorem Pure.paired_pure {ρ : Op (A × B)} {σ : Op (C × D)} (h : Pure ρ) (g : Pure σ) :
    Pure (paired ρ σ) := by
  refine ⟨h.1.paired_state g.1,?_⟩
  obtain ⟨x,rfl⟩ := h.2
  obtain ⟨y,rfl⟩ := g.2
  refine ⟨fun p => x (p.1.1,p.2.1) * y (p.1.2,p.2.2),?_⟩
  ext ⟨⟨a,c⟩,b,d⟩ ⟨⟨a',c'⟩,b',d'⟩
  simp [paired, vecMulVec_apply]
  ring

theorem paired_dropR (ρ : Op (A × B)) (σ : Op (C × D)) :
    dropR (paired ρ σ) = dropR ρ ⊗ₖ dropR σ := by
  ext ⟨a,c⟩ ⟨a',c'⟩
  simp [dropR, paired, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm

end Barrier
