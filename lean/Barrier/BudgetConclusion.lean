import Barrier.BudgetAsymptotic
noncomputable section
open Matrix TwoD TwoD.B Set MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier.Multi
open SquareTrace Schatten
set_option linter.unusedSectionVars false
variable {A B D : Type} [Fintype A] [Fintype B] [Fintype D]
  [DecidableEq A] [DecidableEq B] [DecidableEq D]
variable {ρ σ τ X Y T U V : Op A} {a b c u v s t p q r : ℝ}
variable {f g : ℝ → Op A}

open Block Propagation
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
variable {H η ξ : Alg d} {B₀ : Block.Circuit d} {m T₀ : ℝ}

open Thermal Thermal.Visible
open scoped ComplexConjugate
variable {I : Type} [Fintype I] {P Q R : Finset S} {z : ℂ}
variable {J K : I → Alg d} {W G L M N : Alg d}

open Example
variable {A₁ A₂ F D₁ : Alg d}

open Thermal.Band Schedule
variable {μ : Micro} {n w : ℕ} {loc : S → Point μ n} {periodic : Bool}
variable {ℓ : S → ℕ} {h : Interaction d}

namespace Estimates
open Shell.Rate
variable {Z T₁ x y : ℝ} {j k : ℕ}


/-- Section 12, with an explicit allowed channel. The volume and logarithm bounds
use a common scale Y. In the paper Y can be taken to be 2+h. -/
theorem polynomial_recovery (μ : Micro) (q l : ℕ) (C D : ℝ)
    (hc : logarithmicWidth μ q l ≤ c) :
    ∀ᶠ Y : ℝ in atTop, let w := ⌈c*Real.log Y⌉₊
      ∀ m : ℝ, momentCoeff μ*w ≤ m →
      ∀ {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
      {n : ℕ} {periodic : Bool} {loc : S → Point μ n} {ℓ : S → ℕ} {h : Interaction d}
      {R P Q : Finset S} {η ξ : Alg d},
      Physical μ n periodic loc h R → Lipschitz periodic loc R ℓ → (R.card:ℝ) ≤ C*Y^q →
      P ⊆ below R ℓ (5*w) → below R ℓ (45*w) ⊆ Q →
      Supported d (below R ℓ (60*w))ᶜ (QIT.mlog ξ - μ.β • energy h) →
      State η → State ξ → ξ.PosDef → ‖QIT.mlog ξ‖ ≤ D*((R.card:ℝ)+1+w)^l →
      let s := 1/(2*m)
      ∃ (I : Type) (_ : Fintype I) (J : I → Alg d), Discards P Q J ∧
        Real.exp (-(1-2*s)*QIT.relEnt η ξ/2 - 8) < score J η (μ.β • energy h) s := by
  filter_upwards [recovery_scale μ q l C D hc] with Y hy
  intro w m hm S iS dS d n periodic loc ℓ h R P Q η ξ hh hl hn ha hd hg hη hγ hp hf
  obtain ⟨b,hb,h₁,h₂,hs⟩ := hy m hm R.card hn
  exact multiplicative hh hl hs ha hd hg hη hγ hp hb (hf.trans h₁) h₂

end Estimates

end Barrier.Multi


