import Barrier.Weighted

noncomputable section
open Matrix TwoD Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] {θ : Op S}

def swapCost (θ : Op S) (P : I → Op S) (Q : J → Op S) :=
  weight θ (fun x : I × J => Q x.2 * P x.1 - P x.1 * Q x.2)

theorem swapCost_symm (θ : Op S) (P : I → Op S) (Q : J → Op S) :
    swapCost θ P Q = swapCost θ Q P := by
  unfold swapCost weight
  apply congrArg Real.sqrt
  apply Fintype.sum_equiv (Equiv.prodComm I J)
  intro x
  simp only [Equiv.prodComm_apply,weightSq]
  rw [← neg_sub (P x.1 * Q x.2)]
  rw [conjTranspose_neg,Matrix.neg_mul,neg_mul_neg]
  rfl

theorem swapCost_comp (h : State θ) {P : I → Op S} {Q : J → Op S}
    (p : Stationary θ P) (q : Stationary θ Q) (R : K → Op S) :
    swapCost θ (fun x : I × J => Q x.2 * P x.1) R ≤ swapCost θ P R + swapCost θ Q R := by
  let X (x : (I × J) × K) := R x.2 * (Q x.1.2 * P x.1.1)
  let Y (x : (I × J) × K) := Q x.1.2 * R x.2 * P x.1.1
  let Z (x : (I × J) × K) := Q x.1.2 * P x.1.1 * R x.2
  apply (weight_triangle h X Y Z).trans
  rw [add_comm (swapCost θ P R)]
  apply le_of_eq
  congr 1
  · unfold weight X Y swapCost
    unfold weight
    simp only [Fintype.sum_prod_type,← Matrix.mul_assoc,← Matrix.sub_mul]
    rw [Finset.sum_comm]
    apply congrArg Real.sqrt
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => p.prefix_sum _
  · unfold Y Z swapCost weight
    simp only [Fintype.sum_prod_type,Matrix.mul_assoc,← Matrix.mul_sub]
    apply congrArg Real.sqrt
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => q.suffix_sum _

theorem swapCost_reindex (θ : Op S) (P : I → Op S) (Q : J → Op S) (e : K ≃ I) :
    swapCost θ (P ∘ e) Q = swapCost θ P Q :=
  weight_reindex θ (fun x : I × J => Q x.2 * P x.1 - P x.1 * Q x.2)
    (Equiv.prodCongr e (Equiv.refl J))

theorem swapCost_orders {ρ : Op (A × S × B)} (h : State ρ) (hp : ρ.PosDef) (t : ℝ) :
    swapCost (dropR (dropL ρ)) (emitA ρ t) (emitB ρ t) =
      hs (forwardOrder ρ t - backwardOrder ρ t) := by
  have hw : memory ρ t * (memory ρ t)ᴴ = dropR (dropL ρ) :=
    mpow_gram' (h.full_marginals hp).2.2 t
  rw [swapCost,weight,hs,hs_sections,Fintype.sum_prod_type]
  apply congrArg Real.sqrt
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [weight_gram hw, Matrix.sub_mul,← section_forward,← section_backward]
  rfl

theorem hs_triangle (X Y Z : Op A) : hs (X - Z) ≤ hs (Y - X) + hs (Y - Z) := by
  have h := hs_sum_le (X-Y) (Y-Z)
  have he : hsSq (X-Y) = hsSq (Y-X) := by
    rw [hsSq,hsSq,← neg_sub Y X,conjTranspose_neg,neg_mul_neg]
  rw [sub_add_sub_cancel,hs,he] at h
  apply Real.sqrt_le_iff.mpr
  refine ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _),?_⟩
  rw [add_sq,hs,hs, Real.sq_sqrt (show 0 ≤ hsSq (Y - X) from overlap_nonneg _),
    Real.sq_sqrt (show 0 ≤ hsSq (Y - Z) from overlap_nonneg _)]
  unfold hs at h
  linarith

theorem cheap_emissions {ρ : Op (A × S × B)} (h : State ρ) (hp : ρ.PosDef) :
    ∃ t ∈ Icc (-1:ℝ) 1,
      hs (mpow ρ (edgePoint t) - forwardOrder ρ t) ≤ 2 * Real.sqrt (cmi ρ) ∧
      swapCost (dropR (dropL ρ)) (emitA ρ t) (emitB ρ t) ≤ 4 * Real.sqrt (cmi ρ) := by
  obtain ⟨t,ht,ha,hb⟩ := two_orders h hp
  refine ⟨t,ht,ha,?_⟩
  rw [swapCost_orders h hp]
  apply (hs_triangle _ (mpow ρ (edgePoint t)) _).trans
  linarith

end Barrier


