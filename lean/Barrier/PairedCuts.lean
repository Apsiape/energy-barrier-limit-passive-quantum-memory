import Barrier.MeasuredSep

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


namespace DoubleCut

variable {R : Type} [Fintype R] [DecidableEq R]

def arrange (A R S B : Type) : A × (R × A × R) × S × (B × B) × S ≃
    (A × R × S × B) × A × R × S × B :=
  ⟨fun ⟨a,⟨r,p,u⟩,s,⟨b,q⟩,v⟩ => ((a,r,s,b),p,u,v,q),
    fun ⟨⟨a,r,s,b⟩,p,u,v,q⟩ => (a,(r,p,u),s,(b,q),v),fun _ => rfl,fun _ => rfl⟩

def dual (ρ : Op (A × R × S × B)) (t : ℝ) :=
  (doubled (edgePower ρ t)).submatrix (arrange A R S B) (arrange A R S B)

variable {ρ : Op (A × R × S × B)}

theorem dual_pure (h : State ρ) (t : ℝ) : Pure (dual ρ t) :=
  (doubled_pure (V := edgePower ρ t) (edgePower_unit h t)).relabel _

theorem first_identity (h : State ρ) (t : ℝ) :
    cmi (firstCut (dual ρ t)) = delta ρ t := by
  let b : S × (B × B) × S ≃ (S × B) × S × B :=
    ⟨fun i => ((i.1,i.2.1.1),i.2.2,i.2.1.2),fun i => (i.1.1,(i.1.2,i.2.2),i.2.1),
      fun _ => rfl,fun _ => rfl⟩
  exact cmi_relabel (delta_state h t) (Equiv.refl (A × A)) (Equiv.refl R) b

theorem second_identity (h : State ρ) (t : ℝ) :
    cmi (amsu (dual ρ t)) = delta (joinLeft ρ) t := by
  let a := (Equiv.prodAssoc A R (A × R)).symm
  have hh := cmi_relabel (delta_state h.joinLeft t) a (Equiv.refl S) (Equiv.refl (B × B))
  unfold joinLeft at hh
  rw [edgePower_relabel h] at hh
  unfold delta joinLeft
  rw [edgePower_relabel h]
  exact hh

theorem live_identity (h : State ρ) (t : ℝ) :
    leftTwo (leftTwo (ends (ends (dual ρ t)))) = ends (ends ρ) := by
  have he : dropR (doubled (edgePower ρ t)) = ρ :=
    (doubled_live _).trans (edgePower_gram h t).1
  conv_rhs => rw [← he]
  ext ⟨a,b⟩ ⟨a',b'⟩
  simp only [leftTwo,ends,dual,dropR,submatrix_apply,of_apply,Fintype.sum_prod_type]
  let e : B × S × S × R × A × R ≃ S × R × A × R × S × B :=
    ⟨fun ⟨q,v,s,r,p,u⟩ => (s,r,p,u,v,q),fun ⟨s,r,p,u,v,q⟩ => (q,v,s,r,p,u),
      fun _ => rfl,fun _ => rfl⟩
  simp only [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv e _ _ fun _ => rfl

end DoubleCut
end Barrier

