import Barrier.ShellPair
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
open TwoD TwoD.B
namespace Barrier.Shell
open Schatten Propagation SquareTrace
set_option linter.unusedSectionVars false
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S} {h : Interaction d}
variable {μ : Micro} {L : ℕ} {periodic : Bool} {loc : S → Point μ L}
variable {R P X Y Q F : Finset S} {w u v : ℝ} {i j m : ℕ} {ρ σ : Alg d}

variable {A B C D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]

variable {Z U : Finset S} {E G : Type} [Fintype E] [Fintype G] [DecidableEq E] [DecidableEq G]
open Register RingRecord DoubleCut
variable (h₁ : X ⊆ Y) (h₂ : Y ⊆ Z) (h₃ : Z ⊆ U) (a : Register d X A)
  (b : Register d (gap X Y) B) (c : Register d (gap Y Z) C)
  (f : Register d (gap Z U) D) (g : Register d Uᶜ (E × G))

def rings (ρ : Alg d) : Op (Live A B C D E G) :=
  a.group (b.extend (c.extend (f.extend g h₃) h₂) h₁) ρ

theorem rings_info (hρ : State ρ) :
    let τ := rings h₁ h₂ h₃ a b c f g ρ
    State τ ∧ cmi τ = info ρ h₁ ∧ cmi (joinLeft τ) = info ρ h₂ ∧
      cmi (joinLeft (joinLeft τ)) = info ρ h₃ := by
  obtain ⟨ht,hu,hv⟩ := triple_info h₁ h₂ a b c (f.extend g h₃) hρ
  refine ⟨ht,hu,hv,?_⟩
  dsimp only [rings]
  rw [a.join,Register.join]
  exact Register.cmi_eq _ _ _ _ hρ

theorem rings_bound (hρ : State ρ) :
    bar (rings h₁ h₂ h₃ a b c f g ρ) ≤
      factor * recordSize A B C * (info ρ h₁ ^ (3/8:ℝ) +
        info ρ h₂ ^ (3/8:ℝ) + info ρ h₃ ^ (3/8:ℝ)) := by
  obtain ⟨ht,hu,hv,hw⟩ := rings_info h₁ h₂ h₃ a b c f g hρ
  rw [← hu,← hv,← hw]
  exact bar_bound ht

end Barrier.Shell


