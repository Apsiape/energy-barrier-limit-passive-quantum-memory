import Barrier.TapRemains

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


namespace Assembly.Tap
open RingRecord

variable {X P R W T Z : Type} [Fintype X] [Fintype P] [Fintype R] [Fintype W] [Fintype T]
  [Fintype Z] [DecidableEq X] [DecidableEq P] [DecidableEq R] [DecidableEq W]
  [DecidableEq T] [DecidableEq Z]


open DoubleCut MeasureTheory



variable {η : Op ((X × P) × R × S × W × T × F)}

theorem live_entry (h : State η) (t : ℝ) (a b : X) (p q : RingRecord.Buffer P R S W T) (f g : F) :
    RingRecord.live (vector η t) (a,p,f) (b,q,g) =
      η (fromPatch (patchOf a p) f) (fromPatch (patchOf b q) g) := by
  have he : dropR (doubled (edgePower η t)) = η := (doubled_live _).trans (edgePower_gram h t).1
  refine Eq.trans ?_ (congrArg (fun M => M (fromPatch (patchOf a p) f)
    (fromPatch (patchOf b q) g)) he)
  simp only [RingRecord.live,liveCut,liveCore,moveRight,moveLeft,flipCut,thinLeft,thinRight,
    regroup,ends,amsu,localPerm,dropR,of_apply,submatrix_apply,flipCutEquiv,moveLeftEquiv,
    Equiv.coe_fn_mk,Equiv.prodCongr_apply,Prod.map,Equiv.refl_apply,Equiv.prodAssoc_symm_apply,
    Equiv.prodAssoc_apply,Equiv.trans_apply,Equiv.prodComm_apply,vector,dual,orderFull,arrange,
    orderOutside,fromPatch,patchOf]
  let e : ((F × T) × W) × ((X × P) × R) × S ≃ Live (X × P) R S W T F :=
    ⟨fun ⟨⟨⟨f,t⟩,w⟩,⟨a,r⟩,s⟩ => (a,r,s,w,t,f),
      fun ⟨a,r,s,w,t,f⟩ => (((f,t),w),(a,r),s),fun _ => rfl,fun _ => rfl⟩
  have hex {A B C : Type} [Fintype A] [Fintype B] [Fintype C] (g : A → B → C → ℂ) : ∑ a, ∑ b, ∑ c, g a b c =
      ∑ x : A × B × C, g x.1 x.2.1 x.2.2 := by simp only [Fintype.sum_prod_type]
  rw [hex]
  apply Fintype.sum_equiv e
  intro u
  congr 3
  exact Subsingleton.elim _ _

end Assembly.Tap
end Barrier


