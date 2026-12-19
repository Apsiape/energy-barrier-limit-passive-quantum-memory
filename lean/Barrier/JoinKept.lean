import Barrier.JoinAdded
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

theorem kept_eq (hσ : State σ) (D : Finset S) (hs : U ⊆ V)
    (a : Register d U A) (b : Register d (gap U V) B) (c : Register d Vᶜ F)
    (r : Register m W Y) (s : Register m Wᶜ Z)
    (k : (A × Y × F × Z) × B ≃ Config d × Config m)
    (hk : ∀ u v, k ((a.read u,r.read v,c.read u,s.read v),b.read u) = (u,v)) :
    keptLoss (jointProfile hσ) (left J Dᶜ) (left J D) (left J V) (left J U) (right S Finset.univ)
      (right S W) = cmi (dropR (σ.submatrix k k)) := by
  have h₁ : Disjoint (left J U) (right S W) := lr
  have h₂ : Disjoint (left J U) (left J Vᶜ ∪ right S Wᶜ) :=
    Finset.disjoint_union_right.mpr ⟨ld J (disjoint_compl_right.mono_left hs),lr⟩
  have h₃ : Disjoint (right S W) (left J Vᶜ ∪ right S Wᶜ) :=
    Finset.disjoint_union_right.mpr ⟨lr.symm,rd S disjoint_compl_right⟩
  have he : right S W ∪ (left J Vᶜ ∪ right S Wᶜ) =
      right S Finset.univ ∪ (left J (Finset.univ : Finset S) \ left J V) := by
    ext (x|x) <;> simp
    exact em _
  have hu : left J (gap U V) = (left J U ∪ (right S W ∪ (left J Vᶜ ∪ right S Wᶜ)))ᶜ := by
    ext (x|x) <;> simp [mem_gap]
    tauto
  unfold keptLoss jointProfile
  rw [sides,← he,loss_joint _ (liftL m a) (liftR d r) (far c s) h₁ h₂ h₃]
  unfold joint
  exact congrArg cmi (trace_eq _ (liftL m b) hu (split d m) k (fun x => hk _ _) σ)

end Joined

end Barrier.Assembly


