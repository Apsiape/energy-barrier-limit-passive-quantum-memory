import Barrier.WideLevel
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
open TwoD TwoD.B
namespace Barrier.Wide
open Thermal Thermal.Band Propagation
open Planar Schatten Visible
set_option linter.unusedSectionVars false
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S} {h : Interaction d}
variable {μ : Micro} {L : ℕ} {periodic : Bool} {loc : S → Point μ L}
variable {R P U : Finset S} {i j : Fin μ.D} {a b : Point μ L} {x y : S} {M N : Finset S} {r s t u k g w m n l : ℕ} {p : ℝ}


/-- The target U contains all tests needed by the subtree. -/
def Available (periodic : Bool) (loc : S → Point μ L) (h : Interaction d)
    (R U : Finset S) (m : ℕ) (p : ℝ) : Prop :=
  ∀ P ⊆ U, Broad.Single P (pad periodic loc R P m) (pad periodic loc R P (47*m))
    (boltz (1/p) (μ.β • energy h)) p Remote.bill

theorem available (hu : U ⊆ R) (hc : (pad periodic loc R U (47*m)).card ≤ n)
    (hb : ∀ ℓ : S → ℕ, Lipschitz periodic loc R ℓ → (below R ℓ (47*m)).card ≤ n →
      Broad.Single (below R ℓ 0) (below R ℓ m) (below R ℓ (47*m))
        (boltz (1/p) (μ.β • energy h)) p Remote.bill) :
    Available periodic loc h R U m p := by
  intro P hp M
  have h₀ := hb (grade periodic loc P (47*m)) (grade_lip _ _ _ _ _)
  rw [grade_pad (Nat.zero_le _),grade_pad (show m ≤ 47*m by omega),grade_pad le_rfl] at h₀
  have ht := (Finset.card_le_card (pad_mono hp le_rfl)).trans hc
  obtain ⟨Λ,hl,hr,hf,he⟩ := h₀ ht M
  exact ⟨Λ,hl,fun N => support_mono (hr N) (compl_le_compl
    (pad_self periodic loc (hp.trans hu) 0)),hf,he⟩

end Barrier.Wide


