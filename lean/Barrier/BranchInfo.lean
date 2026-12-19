import Barrier.ConcaveScore

noncomputable section
open Matrix TwoD Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]

open Filter Topology SquareTrace
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

theorem branchH_sum {X : I → Op A} (h : ∀ i, (X i).PosSemidef) :
    ∑ i, branchH (X i) ≤ branchH (∑ i, X i) := by
  apply concave_sum branchH branchH_null (fun _ h => branchH_scale h) _ h
  intro n p φ hφ
  have ht : State (average p φ) := (cq_dropL p φ) ▸ (cq_state p hφ).right
  simp_rw [ht.branchH_eq,(hφ _).branchH_eq]
  exact H_concave p φ hφ

theorem conditional_scale {X : Op (A × B)} (h : X.PosSemidef) (t : ℝ) :
    conditional (t • X) = t * conditional X := by
  have hm : dropR (t • X) = t • dropR X := QIT.ptrR_rsmul _ _
  have hl : (dropR X).IsHermitian := (QIT.ptrR_posSemidef h).isHermitian
  unfold conditional
  rw [hm,H_scale h.isHermitian,H_scale hl,show trace (dropR X) = trace X from QIT.trace_ptrR X]
  ring

theorem conditional_sum {X : I → Op (A × B)} (h : ∀ i, (X i).PosSemidef) :
    ∑ i, conditional (X i) ≤ conditional (∑ i, X i) := by
  have hz : dropR (0 : Op (A × B)) = 0 := by ext; simp [dropR]
  exact concave_sum conditional (by simp [conditional,H_null,hz]) (fun _ h => conditional_scale h)
    (fun _ p φ hφ => (conditional_mix p φ hφ).1) h

theorem contribution_eq (X : Op (A × B)) :
    contribution X = branchH (dropL X) - conditional X := by
  rw [contribution,branchH,conditional,mass,show trace (dropL X) = trace X from QIT.trace_ptrL X]
  ring

theorem conditional_lower {X : Op (A × B)} (h : X.PosSemidef) :
    branchH (dropL X) - 2 * branchH (dropR X) ≤ conditional X := by
  rcases mass_pos_or_zero h with hp|hz
  · have hs := unscale_state h hp
    have ht : H (dropL ((mass X)⁻¹ • X)) ≤ H (dropR ((mass X)⁻¹ • X)) +
        H ((mass X)⁻¹ • X) := by
      have hi := hs.swapped.entropy_triangle
      unfold swap at hi
      rw [H_relabel hs] at hi
      exact hi
    have hh : branchH (dropL ((mass X)⁻¹ • X)) - 2 * branchH (dropR ((mass X)⁻¹ • X)) ≤
        conditional ((mass X)⁻¹ • X) := by
      rw [hs.left.branchH_eq,hs.right.branchH_eq,conditional]
      linarith
    have hl : (dropL X).PosSemidef := QIT.ptrR_posSemidef (h.submatrix (Equiv.prodComm B A))
    have hr : (dropR X).PosSemidef := QIT.ptrR_posSemidef h
    rw [show dropL ((mass X)⁻¹ • X) = (mass X)⁻¹ • dropL X from QIT.ptrL_rsmul _ _,
      show dropR ((mass X)⁻¹ • X) = (mass X)⁻¹ • dropR X from QIT.ptrR_rsmul _ _,
      branchH_scale hl,branchH_scale hr,conditional_scale h,mul_left_comm 2,← mul_sub] at hh
    exact le_of_mul_le_mul_left hh (inv_pos.mpr hp)
  · subst X
    have hl : dropL (0 : Op (A × B)) = 0 := by ext; simp [dropL]
    have hr : dropR (0 : Op (A × B)) = 0 := by ext; simp [dropR]
    simp [conditional,hl,hr,H_null,branchH_null]

/-- Cost of forgetting the auxiliary answer in each classical branch. -/
theorem forget_auxiliary {X : I → Op (A × B)} (h : ∀ i, (X i).PosSemidef) :
    contribution (∑ i, X i) ≤ branchH (dropL (∑ i, X i)) -
      (∑ i, branchH (dropL (X i))) + 2 * ∑ i, branchH (dropR (X i)) := by
  have he := (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => conditional_lower (h i)).trans
    (conditional_sum h)
  rw [Finset.sum_sub_distrib,← Finset.mul_sum] at he
  rw [contribution_eq]
  linarith

theorem EF_le_branch_right {X : I → Op (A × B)} (h : ∀ i, (X i).PosSemidef)
    (hs : State (∑ i, X i)) :
    EF (∑ i, X i) ≤ ∑ i, branchH (dropL (X i)) := by
  obtain ⟨p,φ,hφ,he,ha⟩ := normalize_list h hs
  have hh := EF_convex p φ hφ
  unfold average at ha
  rw [ha] at hh
  apply hh.trans
  rw [← (Fintype.equivFin I).symm.sum_comp (fun i => branchH (dropL (X i)))]
  apply Finset.sum_le_sum
  intro i _
  rw [← he,show dropL (p.p i • φ i) = p.p i • dropL (φ i) from QIT.ptrL_rsmul _ _,
    branchH_scale (hφ i).right.1,(hφ i).right.branchH_eq,← (hφ i).EF_swap]
  exact mul_le_mul_of_nonneg_left (hφ i).swapped.EF_le_entropy (p.nonneg i)

end Barrier


