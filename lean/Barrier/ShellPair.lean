import Barrier.MeanRecord
import Barrier.LiveSeparable
import Barrier.ShellGrouping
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

variable {Z : Finset S}
open Register

def triple (h₁ : X ⊆ Y) (h₂ : Y ⊆ Z) (a : Register d X A) (b : Register d (gap X Y) B)
    (c : Register d (gap Y Z) C) (f : Register d Zᶜ D) (ρ : Alg d) :=
  a.group (b.extend (c.extend f h₂) h₁) ρ

theorem triple_info (h₁ : X ⊆ Y) (h₂ : Y ⊆ Z) (a : Register d X A) (b : Register d (gap X Y) B)
    (c : Register d (gap Y Z) C) (f : Register d Zᶜ D) (hρ : State ρ) :
    let τ := triple h₁ h₂ a b c f ρ
    State τ ∧ cmi τ = info ρ h₁ ∧ cmi (joinLeft τ) = info ρ h₂ := by
  exact ⟨a.state _ hρ,a.cmi_eq b _ h₁ hρ,by
    dsimp only [triple]
    rw [a.join]
    exact (a.expand b h₁).cmi_eq _ _ _ hρ⟩

theorem two_cut_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
      {X Y Z : Finset S} (h₁ : X ⊆ Y) (h₂ : Y ⊆ Z)
      {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
      [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
      (a : Register d X A) (b : Register d (gap X Y) B)
      (c : Register d (gap Y Z) C) (f : Register d Zᶜ D) {ρ : Alg d}, State ρ →
      fOne (ends (ends (triple h₁ h₂ a b c f ρ))) ≤
        K * recordSize A B C ^ 2 *
        (info ρ h₁ ^ (1/32:ℝ) + info ρ h₂ ^ (1/32:ℝ)) := by
  obtain ⟨K,hK,h⟩ := DoubleCut.live_separable
  refine ⟨K,hK,?_⟩
  intro S _ _ d X Y Z h₁ h₂ A B C D _ _ _ _ _ _ _ _ a b c f ρ hρ
  obtain ⟨ht,hu,hv⟩ := triple_info h₁ h₂ a b c f hρ
  rw [← hu,← hv]
  exact h _ _ _ _ _ ht

end Barrier.Shell


