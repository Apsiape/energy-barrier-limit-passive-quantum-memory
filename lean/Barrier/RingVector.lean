import Barrier.LiveSeparable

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


namespace RingRecord

variable {X P R W T Z : Type} [Fintype X] [Fintype P] [Fintype R] [Fintype W] [Fintype T]
  [Fintype Z] [DecidableEq X] [DecidableEq P] [DecidableEq R] [DecidableEq W]
  [DecidableEq T] [DecidableEq Z]


open DoubleCut MeasureTheory


abbrev Live (A R S W T F : Type) := A × R × S × W × T × F

def orderOutside (W T F : Type) : Outside W T F ≃ (W × T × F) × W × T × F :=
  ⟨fun ⟨v,⟨q,u⟩,w⟩ => (v,w,u,q),fun ⟨v,w,u,q⟩ => (v,(q,u),w),fun _ => rfl,fun _ => rfl⟩

def orderFull (A R S W T F : Type) :
    Doubled A R S W T F ≃ A × (R × A × R) × S × ((W × T × F) × W × T × F) × S :=
  (Equiv.refl A).prodCongr ((Equiv.refl _).prodCongr ((Equiv.refl S).prodCongr
    ((orderOutside W T F).prodCongr (Equiv.refl S))))

def vector (ρ : Op (Live A R S W T F)) (t : ℝ) : Op (Doubled A R S W T F) :=
  (dual ρ t).submatrix (orderFull A R S W T F) (orderFull A R S W T F)

variable {ρ : Op (Live A R S W T F)}

theorem vector_pure (h : State ρ) (t : ℝ) : Pure (vector ρ t) :=
  (dual_pure h t).relabel _

theorem first_delta (h : State ρ) (t : ℝ) :
    cmi (firstCut (vector ρ t)) = delta ρ t := by
  let b := (Equiv.refl S).prodCongr ((orderOutside W T F).prodCongr (Equiv.refl S))
  exact (cmi_relabel (dual_pure h t).1.firstCut (Equiv.refl _) (Equiv.refl R) b).trans
    (first_identity h t)

theorem second_delta (h : State ρ) (t : ℝ) :
    cmi (amsu (vector ρ t)) = delta (joinLeft ρ) t :=
  (cmi_relabel (dual_pure h t).1.amsu_state (Equiv.refl _) (Equiv.refl S)
    (orderOutside W T F)).trans (second_identity h t)

theorem third_delta (h : State ρ) (t : ℝ) :
    cmi (thirdCut (vector ρ t)) = delta (joinLeft (joinLeft ρ)) t := by
  let a : ((Interior A R S × S) × A × R) ≃ Interior A R S × Interior A R S :=
    ⟨fun i => (i.1.1,i.2,i.1.2),fun i => ((i.1,i.2.2),i.2.1),fun _ => rfl,fun _ => rfl⟩
  let b := (Equiv.refl (T × F)).prodCongr (Equiv.prodComm F T)
  have hh := cmi_relabel (delta_state h.joinLeft.joinLeft t) a (Equiv.refl W) b
  unfold delta
  have hs := h.joinLeft
  unfold joinLeft at hs hh ⊢
  rw [edgePower_relabel hs,edgePower_relabel h] at hh ⊢
  exact hh

theorem vector_cont (h : State ρ) : Continuous (vector ρ) := by
  apply continuous_matrix
  intro i j
  have he := edgePower_time h
  simp only [vector,dual,doubled,vecMulVec_apply,Pi.star_apply,vectorize,submatrix_apply]
  fun_prop

end RingRecord
end Barrier

