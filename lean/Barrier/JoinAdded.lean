import Barrier.JoinSides
noncomputable section
open Matrix Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
open TwoD TwoD.B
namespace Barrier.Assembly
open Shell
set_option linter.unusedSectionVars false
variable {A B E F Y Z I : Type} [Fintype A] [Fintype B] [Fintype E] [Fintype F]
  [Fintype Y] [Fintype Z] [Fintype I] [DecidableEq A] [DecidableEq B] [DecidableEq E]
  [DecidableEq F] [DecidableEq Y] [DecidableEq Z] [DecidableEq I]


open Register
namespace Joined
variable {S J : Type} [Fintype S] [DecidableEq S] [Fintype J] [DecidableEq J]
  {d : Sites S} {m : Sites J} {U V : Finset S} {W H₀ : Finset J}

variable {σ : Op (Config d × Config m)} {D : Finset S}

def far (c : Register d Vᶜ F) (s : Register m Wᶜ Z) :=
  both (liftL m c) (liftR d s) lr

theorem added_eq (hσ : State σ) (D : Finset S)
    (b : Register d V B) (c : Register d Vᶜ F)
    (r : Register m W Y) (s : Register m Wᶜ Z)
    (k : Y × B × F × Z ≃ Config d × Config m)
    (hk : ∀ u v, k (r.read v,b.read u,c.read u,s.read v) = (u,v)) :
    addedLoss (jointProfile hσ) (left J Dᶜ) (left J D) (left J V) (right S Finset.univ)
      (right S W) = cmi (σ.submatrix k k) := by
  have h₁ : Disjoint (right S W) (left J V) := lr.symm
  have h₂ : Disjoint (right S W) (left J Vᶜ ∪ right S Wᶜ) :=
    Finset.disjoint_union_right.mpr ⟨lr.symm,rd S disjoint_compl_right⟩
  have h₃ : Disjoint (left J V) (left J Vᶜ ∪ right S Wᶜ) :=
    Finset.disjoint_union_right.mpr ⟨ld J disjoint_compl_right,lr⟩
  have he : left J V ∪ (left J Vᶜ ∪ right S Wᶜ) =
      left J (Finset.univ : Finset S) ∪ (right S Finset.univ \ right S W) := by
    ext (x|x) <;> simp
    exact em _
  have hu : right S W ∪ (left J V ∪ (left J Vᶜ ∪ right S Wᶜ)) = Finset.univ := by
    ext (x|x) <;> simp <;> exact em _
  unfold addedLoss jointProfile
  rw [sides,← he,loss_joint _ (liftR d r) (liftL m b) (far c s) h₁ h₂ h₃]
  unfold joint
  exact congrArg cmi (full_eq _ hu (split d m) k (fun x => hk _ _) σ)

end Joined

end Barrier.Assembly


