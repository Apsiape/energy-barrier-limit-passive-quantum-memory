import Barrier.RankProduct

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

theorem factor_pure {ρ : Op (A × B)} (h : Pure ρ) (g : (dropR ρ).rank ≤ 1) :
    ρ = dropR ρ ⊗ₖ dropL ρ := by
  obtain ⟨h,v,rfl⟩ := h
  let V : Matrix A B ℂ := Matrix.of fun a b => v (a,b)
  have hr : dropR (vecMulVec v (star v)) = V * Vᴴ := by
    ext
    simp [V, dropR, Matrix.mul_apply, vecMulVec_apply]
  rw [hr,rank_self_mul_conjTranspose,rank_eq_finrank_span_cols] at g
  obtain ⟨u,hu⟩ := finrank_le_one_iff.mp g
  choose y hy using fun b => hu ⟨V.col b,Submodule.subset_span (Set.mem_range_self b)⟩
  have hv (a : A) (b : B) : v (a,b) = y b * u.val a :=
    (congrFun (congrArg Subtype.val (hy b)) a).symm
  let X := vecMulVec u.val (star u.val)
  let Y := vecMulVec y (star y)
  have he : vecMulVec v (star v) = X ⊗ₖ Y := by
    ext ⟨a,b⟩ ⟨c,d⟩
    simp only [X,Y,vecMulVec_apply,Pi.star_apply,kroneckerMap_apply,hv,star_mul]
    ring
  rw [he]
  have ht := h.2
  rw [he,trace_kronecker] at ht
  ext a b
  simp only [dropR,dropL,of_apply,kroneckerMap_apply,← Finset.mul_sum,← Finset.sum_mul]
  change X a.1 b.1 * Y a.2 b.2 =
    X a.1 b.1 * trace Y * (trace X * Y a.2 b.2)
  linear_combination -(X a.1 b.1 * Y a.2 b.2) * ht

theorem one : states A B 1 = separableStates A B := by
  refine Set.Subset.antisymm (convexHull_min ?_ (convex_convexHull ℝ _)) (inclusion le_rfl)
  intro ρ h
  rw [factor_pure h.1 h.2]
  exact product_sep h.1.1.left h.1.1.right

def cost (ρ : Op (A × B)) (j : ℕ) :=
  sInf ((fun σ => purified ρ σ ^ 2) '' states A B j)

theorem cost_min {ρ : Op (A × B)} (h : State ρ) {j : ℕ} (hj : 1 ≤ j) :
    IsLeast ((fun σ => purified ρ σ ^ 2) '' states A B j) (cost ρ j) := by
  have hc : ContinuousOn (fun σ => purified ρ σ ^ 2) (states A B j) :=
    ((purified_continuous h).pow 2).mono fun _ ht => state ht
  exact ((compact j).image_of_continuousOn hc).isLeast_sInf
    ⟨_,_,inclusion hj (product_sep h.left h.right),rfl⟩

theorem cost_one (ρ : Op (A × B)) : cost ρ 1 = fOne ρ := by rw [cost,one,fOne]

end SchmidtTrial
end Barrier


