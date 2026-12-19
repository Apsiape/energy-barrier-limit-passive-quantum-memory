import Barrier.BlockWitness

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

variable {M : Type} [Fintype M] [DecidableEq M]


theorem steer_effect_sum (ψ : Op (A × E)) (R : I → Op E) :
    steer ψ (∑ i, R i) = ∑ i, steer ψ (R i) := by
  ext a b
  simp only [steer,of_apply,Matrix.sum_apply,Finset.sum_mul]
  conv_lhs =>
    arg 2; ext
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]

/-- Group the square-root columns for each possibly mixed output.
The last effect has probability zero and completes the POVM. -/
theorem mixed_on_purifier {ψ : Op (A × E)} (hp : Pure ψ)
    {X : I → Op A} (hx : ∀ i, (X i).PosSemidef) (hs : ∑ i, X i = dropR ψ) :
    ∃ (P : POVM E) (e : Fin P.count ≃ Option I),
      (∀ i, steer ψ (P.effect (e.symm (some i))) = X i) ∧
      steer ψ (P.effect (e.symm none)) = 0 := by
  obtain ⟨_,v,rfl⟩ := hp
  let V : Matrix A E ℂ := Matrix.of fun a e => v (a,e)
  let W : Matrix A (I × A) ℂ := Matrix.of fun a p => CFC.sqrt (X p.1) a p.2
  have hw (i : I) : ∑ a, columnState W (i,a) = X i := by
    change (∑ a, columnState (CFC.sqrt (X i)) a) = X i
    rw [column_sum,sqrt_adj,CFC.sqrt_mul_sqrt_self _ (hx i).nonneg]
  have hg : V * Vᴴ = W * Wᴴ := by
    have hv : V * Vᴴ = dropR (vecMulVec v (star v)) := by
      ext a b
      simp [V,dropR,Matrix.mul_apply,vecMulVec_apply]
    rw [hv,← hs,← column_sum,Fintype.sum_prod_type]
    simp_rw [hw]
  obtain ⟨T,ht,hvt⟩ := gram_coisometry hg
  let R (i : (I × A) ⊕ E) := ray (fun a => T a i)
  have hr (i) : (R i).PosSemidef := posSemidef_vecMulVec_star_self _
  let M : Option I → Op E := fun x => Option.elim x
    (∑ a : E, R (.inr a)) (fun i => ∑ a : A, R (.inl (i,a)))
  have hm (x) : (M x).PosSemidef := by
    cases x
    · exact Matrix.posSemidef_sum _ (fun _ _ => hr _)
    · exact Matrix.posSemidef_sum _ (fun _ _ => hr _)
  have hh : ∑ i, M i = 1 := by
    have hi : ∑ i, R i = 1 := ray_complete ht
    rw [Fintype.sum_sum_type,Fintype.sum_prod_type] at hi
    rw [Fintype.sum_option,add_comm]
    exact hi
  let e := (Fintype.equivFin (Option I)).symm
  let P : POVM E := ⟨_,M ∘ e,fun i => hm _,(e.sum_comp M).trans hh⟩
  have hb (j) : steer (vecMulVec v (star v)) (R j) =
      columnState (fromCols W (0 : Matrix A E ℂ)) j := by
    refine (ray_branch v T j).trans ?_
    change columnState (V*T) j = _
    rw [hvt]
  have he (j) : P.effect (e.symm j) = M j := congrArg M (e.apply_symm_apply j)
  refine ⟨P,e,?_,?_⟩
  · intro i
    rw [he]
    change steer _ (∑ a : A, R (.inl (i,a))) = _
    rw [steer_effect_sum]
    simp_rw [hb]
    exact hw i
  · rw [he]
    change steer _ (∑ a : E, R (.inr a)) = _
    rw [steer_effect_sum]
    simp_rw [hb]
    ext a b
    simp [columnState,Matrix.sum_apply,vecMulVec_apply]

end Barrier


