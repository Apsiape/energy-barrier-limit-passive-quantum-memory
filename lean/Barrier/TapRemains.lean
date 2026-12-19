import Barrier.TapTrim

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



theorem sum_five (g : A → B → C → D → E → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, g a b c d e =
      ∑ x : A × B × C × D × E, g x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 := by
  simp only [Fintype.sum_prod_type]

theorem sum_four (g : A → B → C → D → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, g a b c d =
      ∑ x : A × B × C × D, g x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  simp only [Fintype.sum_prod_type]

theorem sum_six (g : A → B → C → D → E → F → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f, g a b c d e f =
      ∑ x : A × B × C × D × E × F, g x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 := by
  simp only [Fintype.sum_prod_type]

def reorder (X P R S W T : Type) :
    RingRecord.Buffer P R S W T × S × S × Idle (X × P) R W T ≃
    ((W × T) × T × W) × P × S × S × S × R × (X × P) × R :=
  ⟨fun ⟨⟨⟨⟨p,r⟩,v⟩,w,t⟩,s,u,t',⟨a',r'⟩,w'⟩ =>
      (((w,t),t',w'),p,s,u,v,r,a',r'),
   fun ⟨⟨⟨w,t⟩,t',w'⟩,p,s,u,v,r,a',r'⟩ =>
      ((((p,r),v),w,t),s,u,t',(a',r'),w'),fun _ => rfl,fun _ => rfl⟩

theorem trim_extra (ψ : Op (Doubled (X × P) R S W T F)) (Q : POVM S) :
    trim (extra Q ψ) = RingRecord.remaining Q ψ := by
  ext ⟨a,z,f,i⟩ ⟨b,z',g,j⟩
  simp only [trim,of_apply,extra_entry,RingRecord.remaining,RingRecord.residual,thinRight,thinLeft,flipCut,
    localPerm,submatrix_apply,flipCutEquiv,regroup,Equiv.prodCongr_apply,Prod.map,
    Equiv.refl_apply,Equiv.prodAssoc_symm_apply,ends,observe,exteriorEquiv,Equiv.coe_fn_mk]
  by_cases he : z = z'
  · simp only [ite_eq_left he,Finset.mul_sum]
    rw [sum_four,sum_six]
    exact Fintype.sum_equiv (reorder X P R S W T) _ _ fun _ => rfl
  · simp [he]

end Assembly.Tap
end Barrier


