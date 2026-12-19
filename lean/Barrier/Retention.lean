import Barrier.SiteLift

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

def retainOrder (A M S C B E : Type) :
    ((((A × M) × S × B) × E) × C) ≃ Joint A M S C B E :=
  ⟨fun x => (((x.1.1.1,x.1.1.2.1),x.2),x.1.1.2.2,x.1.2),
    fun x => (((x.1.1.1,x.1.1.2,x.2.1),x.2.2),x.1.2),fun _ => rfl,fun _ => rfl⟩

def retain (X : Op (Joint A M S C B E)) :=
  dropR (X.submatrix (retainOrder A M S C B E) (retainOrder A M S C B E))

theorem retain_pos {X : Op (Joint A M S C B E)} (h : X.PosSemidef) :
    (retain X).PosSemidef := QIT.ptrR_posSemidef (h.submatrix _)

theorem retain_sum (X : J → Op (Joint A M S C B E)) :
    ∑ z, retain (X z) = retain (∑ z, X z) := by
  unfold retain
  rw [← dropR_sum]
  congr 1
  ext i j
  simp [Matrix.sum_apply]

theorem retain_product (τ : Op ((A × M) × S × B)) {ζ : Op (C × E)} (h : State ζ) :
    dropR (retain (paired (joinLeft τ) ζ)) = τ := by
  ext i j
  have he : ∑ e, ∑ c, ζ (c,e) (c,e) = 1 := by
    rw [Finset.sum_comm,← Fintype.sum_prod_type (fun p : C × E => ζ p p)]
    exact h.2
  simp [retain,dropR,paired,joinLeft,retainOrder,← Finset.mul_sum,he]

theorem retain_project (X : Op (Joint A M S C B E)) (R : Op E) :
    projectAU (steer (retain X) R) = steer (keepAU X) R := by
  ext i j
  simp only [projectAU,regroup,ends,steer,retain,dropR,keepAU,joinLeft,submatrix_apply,
    of_apply,Fintype.sum_prod_type,Finset.mul_sum,retainOrder,liftAux,Equiv.coe_fn_mk,
    Equiv.prodAssoc_symm_apply,Equiv.prodAssoc_apply]
  have rot {K L N : Type} [Fintype K] [Fintype L] [Fintype N] (f : K → L → N → ℂ) :
      (∑ k, ∑ l, ∑ n, f k l n) = ∑ n, ∑ k, ∑ l, f k l n := by
    conv_lhs =>
      arg 2; ext
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  rw [rot]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [rot]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [← rot]

theorem retained_sites {τ : Op ((A × M) × S × U)} {ζ : Op (C × E)}
    (ht : State τ) (hz : State ζ) {X : J → Op (Chosen A M S U C E q)}
    (hx : ∀ z, (X z).PosSemidef)
    (hs : ∑ z, X z = paired (joinLeft (selected τ q)) ζ) (P : POVM E) (i : Fin q) :
    LiftedSite τ (fun p : J × Fin P.count => steer (keepAU (X p.1)) (P.effect p.2)) i := by
  let W (p : J × Fin P.count) := steer (retain (X p.1)) (P.effect p.2)
  have hw (p) : (W p).PosSemidef := steer_positive (retain_pos (hx _)) P _
  have he : ∑ p, W p = selected τ q := by
    rw [Fintype.sum_prod_type]
    simp only [W,steer_sum,← dropR_sum,retain_sum,hs,retain_product _ hz]
  have hi := site_lift ht hw he i
  simp only [W,retain_project] at hi
  exact hi

end Barrier


