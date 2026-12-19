import Barrier.RightOnly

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


variable {U : Type} [Fintype U] [DecidableEq U] {q k : ℕ}

theorem split_product (ρ : Op (A × B)) (e : Layout q k) :
    localPerm (copies ρ (q+k)) (splitRows e A).symm (splitRows e B).symm =
      paired (copies ρ q) (copies ρ k) := by
  rw [← place_product e]
  ext x y
  simp [place,localPerm,Prod.map]

def splitAMS (A M S : Type) (e : Layout q k) :=
  (Equiv.prodCongr (zipAMS A M S q) (Equiv.refl _)).trans
    (splitRows e ((A × M) × S)).symm

theorem split_selected (τ : Op ((A × M) × S × U)) (e : Layout q k) :
    localPerm (copies (joinLeft τ) (q+k)) (splitAMS A M S e) (splitRows e U).symm =
      paired (joinLeft (selected τ q)) (copies (joinLeft τ) k) := by
  have hh := split_product (joinLeft τ) e
  exact congrArg (fun Z => localPerm Z (Equiv.prodCongr (zipAMS A M S q) (Equiv.refl _))
    (Equiv.refl _)) hh

theorem localPerm_sum (X : I → Op (A × B)) (a : C ≃ A) (b : D ≃ B) :
    ∑ z, localPerm (X z) a b = localPerm (∑ z, X z) a b := by
  ext x y
  simp [localPerm,Matrix.sum_apply]

theorem dropL_localPerm (X : Op (A × B)) (a : C ≃ A) (b : D ≃ B) :
    dropL (localPerm X a b) = (dropL X).submatrix b b := by
  ext x y
  exact Fintype.sum_equiv a _ _ (fun _ => rfl)

theorem branchH_relabel {X : Op A} (h : X.PosSemidef) (e : B ≃ A) :
    branchH (X.submatrix e e) = branchH X := by
  rw [branchH,branchH,H_positive_relabel h,mass,QIT.trace_submatrix_equiv']
  rfl

theorem sampled_of_cq (w : SampleCQ) : SampledBlocks := by
  intro A M S U _ _ _ _ _ _ _ _ τ ht q hq ε hε
  have := ht.right.right.inhabited
  obtain ⟨k,hk⟩ := w U q hq ε hε
  let ζ := copies (joinLeft τ) k
  have hz : State ζ := ht.joinLeft.copied k
  have hn := ht.joinLeft.copied (q+k)
  obtain ⟨n,X,hx,hs,ho⟩ := optimal_branches hn
  have hy (z) : (dropL (X z)).PosSemidef :=
    QIT.ptrR_posSemidef ((hx z).submatrix (Equiv.prodComm _ _))
  have hv : State (∑ z, dropL (X z)) := by
    rw [← dropL_sum,hs]
    exact hn.right
  obtain ⟨e,P,hP⟩ := hk (Fin n) _ hy hv
  let a := splitAMS A M S e
  let b := (splitRows e U).symm
  let Z z := localPerm (X z) a b
  have hb : localPerm (copies (joinLeft τ) (q+k)) a b =
      paired (joinLeft (selected τ q)) ζ := split_selected τ e
  have hZ (z) : (Z z).PosSemidef := (hx z).submatrix (Equiv.prodCongr a b)
  have hsum : ∑ z, Z z = paired (joinLeft (selected τ q)) ζ := by
    unfold Z
    rw [localPerm_sum,hs,hb]
  refine ⟨Fin k → (A × M) × S,Fin k → U,Fin n,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,ζ,Z,P,hz,hZ,hsum,?_,retained_sites ht hz hZ hsum P,?_⟩
  · rw [← hb]
    apply Eq.trans _ (hn.EF_relabel a b).symm
    unfold Z
    simp_rw [dropL_localPerm,branchH_relabel (hy _),ho]
  · simp_rw [deficit_steer]
    unfold Z
    simp_rw [dropL_localPerm]
    exact hP

theorem theoremE_of_cq (w : SampleCQ) : TheoremE_statement :=
  theoremE_of_sampling (sampled_of_cq w)

end Barrier


