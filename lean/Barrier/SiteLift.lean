import Barrier.FinishCopy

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


variable {U : Type} [Fintype U] [DecidableEq U] {q : ℕ}

abbrev RowFour (A M S U : Type) (q : ℕ) := Registers A M q × Registers S U q

def joinFour (A M S U : Type) (q : ℕ) :
    (((A × M) × S × U) × RowFour A M S U q) ≃ RowFour A M S U (q+1) :=
  (Equiv.prodProdProdComm _ _ _ _).trans
    (Equiv.prodCongr (joinPair A M q) (joinPair S U q))

def firstFour (X : Op (RowFour A M S U (q+1))) :=
  dropR (X.submatrix (joinFour A M S U q) (joinFour A M S U q))

theorem firstFour_selected {τ : Op ((A × M) × S × U)} (h : State τ) (q : ℕ) :
    firstFour (selected τ (q+1)) = τ := by
  have ht : ∑ a, selected τ q a a = 1 := (h.selected_state q).2
  ext i j
  change (∑ x : RowFour A M S U q, ∏ t : Fin (q+1), τ
    (((consPair i.1 x.1).1 t,(consPair i.1 x.1).2 t),(consPair i.2 x.2).1 t,(consPair i.2 x.2).2 t)
    (((consPair j.1 x.1).1 t,(consPair j.1 x.1).2 t),(consPair j.2 x.2).1 t,(consPair j.2 x.2).2 t))
    = τ i j
  simp only [consPair,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,Prod.mk.eta,← Finset.mul_sum]
  exact (congrArg (τ i j * ·) ht).trans (mul_one _)

def permFour (A M S U : Type) (e : Equiv.Perm (Fin q)) :=
  Equiv.prodCongr (permBoth A M e) (permBoth S U e)

theorem selected_perm (τ : Op ((A × M) × S × U)) (e : Equiv.Perm (Fin q)) :
    (selected τ q).submatrix (permFour A M S U e) (permFour A M S U e) = selected τ q := by
  ext i j
  exact e.symm.prod_comp (fun k => τ ((i.1.1 k,i.1.2 k),i.2.1 k,i.2.2 k)
    ((j.1.1 k,j.1.2 k),j.2.1 k,j.2.2 k))

theorem project_perm (X : Op (RowFour A M S U q)) (e : Equiv.Perm (Fin q)) :
    projectAU (X.submatrix (permFour A M S U e) (permFour A M S U e)) =
      shuffle (projectAU X) e := by
  ext i j
  simp only [projectAU,ends,regroup,submatrix_apply,shuffle,of_apply]
  apply Fintype.sum_equiv (permRow M e)
  intro m
  apply Fintype.sum_equiv (permRow S e)
  intro s
  rfl

def traceLayout (A M S U : Type) (q : ℕ) :
    ((M × S) × RowFour A M S U q) ≃ Registers A U q × Registers M S (q+1) where
  toFun x := ((x.2.1.1,x.2.2.2),consPair x.1 (x.2.1.2,x.2.2.1))
  invFun y := ((y.2.1 0,y.2.2 0), (y.1.1,Fin.tail y.2.1),Fin.tail y.2.2,y.1.2)
  left_inv x := by simp [consPair]
  right_inv y := by simp [consPair]

theorem project_first (X : Op (RowFour A M S U (q+1))) :
    projectAU (firstFour X) = matchedPair (projectAU X) 0 := by
  ext i j
  rw [matched_zero]
  simp only [projectAU,firstFour,ends,regroup,dropR,submatrix_apply,of_apply]
  rw [← Fintype.sum_prod_type',← Fintype.sum_prod_type']
  conv_rhs =>
    arg 2; ext
    rw [← Fintype.sum_prod_type']
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (traceLayout A M S U q) _ _ (fun _ => rfl)

theorem site_lift {τ : Op ((A × M) × S × U)} (h : State τ)
    {X : J → Op (RowFour A M S U q)} (hx : ∀ j, (X j).PosSemidef)
    (hs : ∑ j, X j = selected τ q) (i : Fin q) :
    LiftedSite τ (fun j => projectAU (X j)) i := by
  cases q with
  | zero => exact Fin.elim0 i
  | succ q =>
    let e := Equiv.swap (0 : Fin (q+1)) i
    let f := permFour A M S U e
    refine ⟨fun j => firstFour ((X j).submatrix f f),fun j =>
      QIT.ptrR_posSemidef (((hx j).submatrix f).submatrix _),?_,?_⟩
    · rw [← firstFour_selected h q]
      conv_rhs => rw [← selected_perm τ e,← hs]
      rw [firstFour]
      simp only [firstFour,← dropR_sum]
      congr 1
      ext a b
      simp [Matrix.sum_apply,f]
    · intro j
      rw [project_first,project_perm,matched_shuffle,show e 0 = i from Equiv.swap_apply_left _ _]

end Barrier


