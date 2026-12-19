import Barrier.SplitSite

noncomputable section
open Matrix TwoD Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]

open Filter Topology SquareTrace
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

variable {m : ℕ}

theorem deficit_cons {X : Op (Fin (m+1) → A)} (h : State X) :
    deficit X = mi (splitSite X 0) + deficit (tailState X) := by
  have ht := h.splitSite_state 0
  have he : H (splitSite X 0) = H X := H_relabel h _
  rw [deficit,Fin.sum_univ_succ,mi,deficit,← splitSite_left,ht.left.branchH_eq,
    h.branchH_eq,h.tail_state.branchH_eq,he]
  simp_rw [tail_site]
  unfold tailState
  ring

theorem deficit_sum {X : Op (Fin (m+1) → A)} (h : State X) :
    deficit X ≤ ∑ i, mi (splitSite X i) := by
  induction m with
  | zero =>
    rw [deficit_cons h,Fin.sum_univ_one,deficit,h.tail_state.branchH_eq,
      h.tail_state.H_trivial]
    simp
  | succ m ih =>
    rw [deficit_cons h,Fin.sum_univ_succ]
    exact add_le_add le_rfl ((ih h.tail_state).trans (Finset.sum_le_sum fun i _ => tail_info h i))

theorem atSite_positive {X : Op (Fin (m+1) → A)} (h : X.PosSemidef) (i : Fin (m+1)) :
    (atSite X i).PosSemidef := by
  rw [← splitSite_left]
  exact QIT.ptrR_posSemidef (h.submatrix _)

theorem deficit_scale {X : Op (Fin (m+1) → A)} (h : X.PosSemidef) (t : ℝ) :
    deficit (t • X) = t * deficit X := by
  have he (i : Fin (m+1)) : atSite (t • X) i = t • atSite X i := by
    rw [← splitSite_left,← splitSite_left]
    exact QIT.ptrR_rsmul t (splitSite X i)
  simp only [deficit,he,branchH_scale (atSite_positive h _),branchH_scale h,mul_sub,Finset.mul_sum]

theorem deficit_contributions {X : Op (Fin (m+1) → A)} (h : X.PosSemidef) :
    deficit X ≤ ∑ i, contribution (splitSite X i) := by
  rcases mass_pos_or_zero h with hp|hz
  · have hs := unscale_state h hp
    have he := deficit_sum hs
    have hl (i : Fin (m+1)) : splitSite ((mass X)⁻¹ • X) i =
        (mass X)⁻¹ • splitSite X i := rfl
    have ht (i : Fin (m+1)) : (splitSite X i).PosSemidef := h.submatrix _
    simp_rw [deficit_scale h,← contribution_state (hs.splitSite_state _),hl,
      contribution_smul (ht _),← Finset.mul_sum] at he
    exact le_of_mul_le_mul_left he (inv_pos.mpr hp)
  · subst X
    have he (i : Fin (m+1)) : splitSite (0 : Op (Fin (m+1) → A)) i = 0 := rfl
    simp [deficit,← splitSite_left,he,contribution_null,branchH_null,
      show dropR (0 : Op (A × (Fin m → A))) = 0 by ext; simp [dropR]]

theorem deficit_gain (A : Type) [Fintype A] [DecidableEq A] (m : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (P : POVM (Fin m → A)) (K : ℝ), 0 ≤ K ∧
      ∀ X : Op (Fin (m+1) → A), X.PosSemidef →
        deficit X ≤ ε * mass X + K * ∑ i, purityGain P (splitSite X i) := by
  obtain ⟨P,hP⟩ := informative_exists (Fin m → A)
  let t := ε / (m+1:ℝ)
  obtain ⟨K,hK,h⟩ := contribution_gain A hP (show 0 < t by unfold t; positivity)
  refine ⟨P,K,hK,fun X hx => ?_⟩
  have hi (i : Fin (m+1)) : (splitSite X i).PosSemidef := hx.submatrix _
  have hm (i : Fin (m+1)) : mass (splitSite X i) = mass X := by
    rw [mass,splitSite,QIT.trace_submatrix_equiv']
    rfl
  apply ((deficit_contributions hx).trans
    (Finset.sum_le_sum fun i _ => h _ (hi i))).trans
  simp only [hm,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  apply le_of_eq
  unfold t
  field_simp

end Barrier


