import Barrier.NestedLevels
noncomputable section
open Matrix TwoD TwoD.B Set MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier.Nested
open Multi
open SquareTrace Schatten
set_option linter.unusedSectionVars false
variable {A B D : Type} [Fintype A] [Fintype B] [Fintype D]
  [DecidableEq A] [DecidableEq B] [DecidableEq D]
variable {ρ σ τ X Y T U V : Op A} {a b c u v s t p q r : ℝ}
variable {f g : ℝ → Op A}

open Block Propagation
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
variable {H η ξ : Alg d} {B₀ : Block.Circuit d} {m : ℝ} {k : ℕ}

open Thermal Thermal.Visible
open scoped ComplexConjugate
variable {I : Type} [Fintype I] {P Q R : Finset S} {z : ℂ}
variable {J K : I → Alg d} {W G L M N : Alg d}

open Example
variable {Φ Ψ : ChannelSpace d}

open Thermal.Band Schedule
variable {μ : Micro} {n w : ℕ} {loc : S → Point μ n} {periodic : Bool}
variable {ℓ : S → ℕ} {h : Interaction d} {F U D₀ : Finset S}

variable {i j l : ℕ}

structure Ready (μ : Micro) (R : Finset S) (w k : ℕ) : Prop where
  radius : ∀ F ⊆ R, Scale μ F R w k
  recovery : ∃ b : ℝ, 10 ≤ b ∧ k*margin μ R w+1 ≤ b ∧ sizeBound μ R.card ≤ b ∧
    Multi.Budget μ R.card w (1/(2*(k:ℝ))) (34*b) (1020*b) (Multi.Estimates.speed μ)

set_option maxHeartbeats 500000 in
theorem pair_bound (hh : Physical μ n periodic loc h R)
    (hd : (Fintype.card (Config d):ℝ) ≤ Real.exp (regionSize (uniformBounds μ) R))
    (hl : Lipschitz periodic loc R ℓ) (hs : Ready μ R w k)
    (hq : below R ℓ (i+100*w) ⊆ Q) (hw : W.PosDef)
    (ho : Optimal (below R ℓ i) Q (centered h μ.β R) W k Φ)
    (ho' : Optimal (below R ℓ (i+100*w)) Q (centered h μ.β R) W k Ψ) :
    PairBound (below R ℓ i) Q (centered h μ.β R) W k Φ Ψ := by
  let F := below R ℓ (i+80*w)
  let U := below R ℓ (i+60*w)
  let P := below R ℓ (i+100*w)
  have hf : F ⊆ R := Finset.filter_subset _ _
  have hs' := hs.radius F hf
  have hi : region periodic loc F w ∩ R ⊆ P :=
    level_ball (w := w) hl le_rfl (by omega)
  have hj : region periodic loc U μ.r ∩ R ⊆ F :=
    level_ball hl hs'.deep (by omega)
  obtain ⟨γ,hγ,hγ',h₁,h₂,h₃⟩ := entropy_adjacent hh hs' hd (Finset.filter_subset _ _) hf
    (Finset.filter_subset _ _) hi hj hw (below_mono _ _ (by omega)) ho ho'
  obtain ⟨b,hb,hb',hn,hBudget⟩ := hs.recovery
  have h₄ : Supported d (below R (offset ℓ i) (60*w))ᶜ
      (QIT.mlog γ - μ.β • energy (active h R)) := by
    rw [offset_below,active_center]
    exact h₁
  have h₅ : below R ℓ i ⊆ below R (offset ℓ i) (5*w) := by
    rw [offset_below]
    exact below_mono _ _ (by omega)
  have h₆ : below R (offset ℓ i) (45*w) ⊆ Q := by
    rw [offset_below]
    exact (below_mono _ _ (by omega)).trans hq
  obtain ⟨I,hI,K,hK,hscore⟩ := multiplicative (active_physical hh) (offset_lip hl i)
    hBudget h₅ h₆ h₄ (density_state (ho.pd hw) _ hs'.moment) hγ hγ' hb (h₂.trans hb') hn
  rw [active_center] at hscore
  exact ⟨I,hI,K,_,hK,h₃,hscore⟩

end Barrier.Nested


