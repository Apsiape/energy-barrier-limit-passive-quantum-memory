import Barrier.JoinLive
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

def outputOrder (m : Sites J) (a : Register d U A) (b : Register d Uᶜ B) :
    B × Config m × A ≃ Config d × Config m :=
  ⟨fun x => ((a.division b).symm (x.2.2,x.1),x.2.1),
    fun x => ((a.division b x.1).2,x.2,(a.division b x.1).1),
    by intro x; simp,by intro x; simp⟩

theorem system_eq (hσ : State σ) (a : Register d U A) (b : Register d Uᶜ B) :
    (jointProfile hσ).loss (left J U) (right S Finset.univ)
      (left J Uᶜ ∪ right S Finset.univ) =
    cmi (σ.submatrix (outputOrder m a b) (outputOrder m a b)) := by
  let u := liftL m a
  let v := liftR d (whole m)
  let w := liftL m b
  have h₁ : Disjoint (left J U) (right S (Finset.univ : Finset J)) := lr
  have h₂ : Disjoint (left J U) (left J Uᶜ) := ld J disjoint_compl_right
  have h₃ : Disjoint (right S (Finset.univ : Finset J)) (left J Uᶜ) := lr.symm
  have hu : left J U ∪ (right S Finset.univ ∪ left J Uᶜ) = Finset.univ := by
    ext (x|x) <;> simp
    exact em _
  let k := (flipCutEquiv B (Config m) A).trans (outputOrder m a b)
  have hk (x) : k (u.read x,v.read x,w.read x) = split d m x :=
    Prod.ext ((a.division b).symm_apply_apply (split d m x).1) rfl
  unfold jointProfile
  rw [Finset.union_comm (left J Uᶜ),loss_joint _ u v w h₁ h₂ h₃]
  unfold joint
  have ht := full_eq (both u (both v w h₃) (Finset.disjoint_union_right.mpr ⟨h₁,h₂⟩))
    hu (split d m) k hk σ
  have hh := cmi_flip (hσ.relabel (outputOrder m a b))
  refine Eq.trans ?_ hh
  exact congrArg cmi ht

end Joined

end Barrier.Assembly


