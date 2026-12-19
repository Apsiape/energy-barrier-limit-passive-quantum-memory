import Barrier.CostNinth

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


theorem cmi_as_diff {ρ : Op (A × S × B)} (h : State ρ) :
    cmi ρ = conditional (dropL ρ) - conditional (joinLeft ρ) := by
  have he : H (joinLeft ρ) = H ρ := H_relabel h _
  rw [conditional,conditional,he]
  change cmi ρ = _ - (H ρ - H (leftTwo ρ))
  unfold cmi
  ring

def moveLeftEquiv (A C S B : Type) : C × (A × S) × B ≃ (A × C) × S × B :=
  ⟨fun x => ((x.2.1.1,x.1),x.2.1.2,x.2.2),
   fun x => (x.1.2,(x.1.1,x.2.1),x.2.2), fun _ => rfl, fun _ => rfl⟩

def moveLeft (ρ : Op ((A × C) × S × B)) : Op (C × (A × S) × B) :=
  ρ.submatrix (moveLeftEquiv A C S B) (moveLeftEquiv A C S B)

def thinLeft (ρ : Op ((A × C) × S × B)) : Op (A × S × B) :=
  ends (regroup ρ)

variable {ρ : Op ((A × C) × S × B)}

theorem State.moveLeft (h : State ρ) : State (Barrier.moveLeft ρ) := h.relabel _
theorem State.thinLeft (h : State ρ) : State (Barrier.thinLeft ρ) := (h.relabel _).outer

/-- Chain rule in the orientation needed for trimming the two ends of a cut. -/
theorem cmi_chain_left (h : State ρ) :
    cmi ρ = cmi (thinLeft ρ) + cmi (moveLeft ρ) := by
  let e : C × A × S ≃ (A × C) × S :=
    ⟨fun x => ((x.2.1,x.1),x.2.2),fun x => (x.1.2,x.1.1,x.2),fun _ => rfl,fun _ => rfl⟩
  have he : conditional (joinLeft (moveLeft ρ)) = conditional (joinLeft ρ) :=
    conditional_relabel h.joinLeft e (Equiv.refl B)
  have hf : dropL (thinLeft ρ) = dropL ρ := by
    ext i j
    simp [thinLeft,regroup,ends,dropL,Fintype.sum_prod_type]
  have hg : dropL (moveLeft ρ) = joinLeft (thinLeft ρ) := rfl
  rw [cmi_as_diff h,cmi_as_diff h.thinLeft,cmi_as_diff h.moveLeft,he,hf,hg]
  ring

theorem cmi_thin_left (h : State ρ) : cmi (thinLeft ρ) ≤ cmi ρ :=
  (le_add_of_nonneg_right h.moveLeft.cmi_nonneg).trans_eq (cmi_chain_left h).symm

theorem cmi_move_left (h : State ρ) : cmi (moveLeft ρ) ≤ cmi ρ :=
  (le_add_of_nonneg_left h.thinLeft.cmi_nonneg).trans_eq (cmi_chain_left h).symm


theorem cmi_relabel {τ : Op (A × S × B)} (h : State τ) (a : C ≃ A) (s : D ≃ S) (b : E ≃ B) :
    cmi (localPerm τ a (s.prodCongr b)) = cmi τ := by
  have ht : State (localPerm τ a (s.prodCongr b)) := h.relabel _
  have hd : dropL (localPerm τ a (s.prodCongr b)) = localPerm (dropL τ) s b := by
    ext i j
    exact Fintype.sum_equiv a _ _ (fun _ => rfl)
  rw [cmi_as_diff ht,cmi_as_diff h,hd,conditional_relabel h.right]
  exact congrArg (conditional (dropL τ) - ·)
    (conditional_relabel h.joinLeft (a.prodCongr s) b)

def flipCutEquiv (A S B : Type) : B × S × A ≃ A × S × B :=
  ⟨fun x => (x.2.2,x.2.1,x.1),fun x => (x.2.2,x.2.1,x.1),fun _ => rfl,fun _ => rfl⟩

def flipCut (τ : Op (A × S × B)) : Op (B × S × A) :=
  τ.submatrix (flipCutEquiv A S B) (flipCutEquiv A S B)

theorem State.flipCut {τ : Op (A × S × B)} (h : State τ) : State (Barrier.flipCut τ) :=
  h.relabel _

theorem cmi_flip {τ : Op (A × S × B)} (h : State τ) : cmi (flipCut τ) = cmi τ := by
  have hd : H (dropR (dropL (flipCut τ))) = H (dropR (dropL τ)) := by
    congr 1
    ext i j
    exact Finset.sum_comm
  have hl : H (leftTwo (flipCut τ)) = H (dropL τ) := H_relabel h.right (Equiv.prodComm B S)
  have hr : H (dropL (flipCut τ)) = H (leftTwo τ) := H_relabel h.pair (Equiv.prodComm S A)
  have hf : H (flipCut τ) = H τ := H_relabel h _
  rw [cmi,cmi,hd,hl,hr,hf,add_comm]

def thinRight (τ : Op (A × S × B × C)) : Op (A × S × B) :=
  flipCut (thinLeft (flipCut τ))

def moveRight (τ : Op (A × S × B × C)) : Op (A × (S × B) × C) :=
  localPerm (flipCut (moveLeft (flipCut τ))) (Equiv.refl A)
    ((Equiv.prodComm S B).prodCongr (Equiv.refl C))

variable {τ : Op (A × S × B × C)}

theorem State.thinRight (h : State τ) : State (Barrier.thinRight τ) :=
  h.flipCut.thinLeft.flipCut

theorem State.moveRight (h : State τ) : State (Barrier.moveRight τ) :=
  h.flipCut.moveLeft.flipCut.relabel _

theorem cmi_chain_right (h : State τ) :
    cmi τ = cmi (thinRight τ) + cmi (moveRight τ) := by
  unfold thinRight moveRight
  rw [cmi_relabel h.flipCut.moveLeft.flipCut, cmi_flip h.flipCut.thinLeft,
    cmi_flip h.flipCut.moveLeft, ← cmi_chain_left h.flipCut, cmi_flip h]

theorem cmi_thin_right (h : State τ) : cmi (thinRight τ) ≤ cmi τ :=
  (le_add_of_nonneg_right h.moveRight.cmi_nonneg).trans_eq (cmi_chain_right h).symm

theorem cmi_move_right (h : State τ) : cmi (moveRight τ) ≤ cmi τ :=
  (le_add_of_nonneg_left h.thinRight.cmi_nonneg).trans_eq (cmi_chain_right h).symm

end Barrier

