import Barrier.JoinKept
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

theorem live_eq (hσ : State σ) (D : Finset S) (hs : U ⊆ V)
    (a : Register d U A) (b : Register d (gap U V) B) (c : Register d Vᶜ F)
    (k : A × B × F ≃ Config d)
    (hk : ∀ u, k (a.read u,b.read u,c.read u) = u) :
    liveLoss (jointProfile hσ) (left J Dᶜ) (left J D) (left J U) (left J V) =
      cmi ((dropR σ).submatrix k k) := by
  have h₁ : Disjoint (left J U) (left J (gap U V)) := ld J
    (Finset.disjoint_left.mpr fun _ hi hj => (mem_gap.mp hj).2 hi)
  have h₂ := ld J (show Disjoint U Vᶜ from disjoint_compl_right.mono_left hs)
  have h₃ : Disjoint (left J (gap U V)) (left J Vᶜ) := ld J
    (disjoint_compl_right.mono_left (fun _ hi => (mem_gap.mp hi).1))
  have he : left J (gap U V) ∪ left J Vᶜ = left J (Finset.univ : Finset S) \ left J U := by
    ext (x|x) <;> simp [mem_gap]
    have : x ∈ U → x ∈ V := fun hi => hs hi
    tauto
  have hu : right S (Finset.univ : Finset J) =
      (left J U ∪ (left J (gap U V) ∪ left J Vᶜ))ᶜ := by
    ext (x|x) <;> simp [mem_gap]
    tauto
  unfold liveLoss jointProfile
  rw [sides,← he,← gap_eq,loss_joint _ (liftL m a) (liftL m b) (liftL m c) h₁ h₂ h₃]
  unfold joint
  have ht := trace_eq (both (liftL m a) (both (liftL m b) (liftL m c) h₃)
    (Finset.disjoint_union_right.mpr ⟨h₁,h₂⟩)) (liftR d (whole m)) hu (split d m)
    (k.prodCongr (Equiv.refl _)) (fun x => Prod.ext (hk _) rfl) σ
  exact congrArg cmi ht


end Joined

end Barrier.Assembly


