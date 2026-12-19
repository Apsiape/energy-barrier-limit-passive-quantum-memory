import Barrier.PlaneRoom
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

variable {E G I J : Type} [Fintype E] [Fintype G] [Fintype I] [Fintype J]
  [DecidableEq E] [DecidableEq G] [DecidableEq I] [DecidableEq J]
variable {Z : ℕ → Finset S} {n : ℕ}
open Register RingRecord DoubleCut

namespace Plane
open Thermal.Band.PlanarScale
variable {H C c₀ : ℝ} {W N : ℕ} {U : Finset S}

theorem chains (periodic : Bool) (loc : S → Point μ L) (R : Finset S) (W : ℕ)
    (V : Set (Point μ L)) :
    Five (occupied loc R V) (zone periodic loc R (occupied loc R V) W) :=
  five (Nat.cast_nonneg _) (Finset.filter_subset _ _)

def LocalLaw (μ : Micro) (C₀ c₀ : ℝ) (h₀ : ℕ) : Prop :=
  let H : ℝ := 2+h₀
  let W := width c₀ H
  let p := exponent μ C₀ c₀ H
  ∀ {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
    {L : ℕ} {periodic : Bool} {loc : S → Point μ L} {h : Interaction d} {R : Finset S},
  Physical μ L periodic loc h R → ∀ (V : Set (Point μ L)), PieceShape μ L W H V →
    let P := occupied loc R V
    let U := tests periodic loc R V (testWidth W H)
    let Z := zone periodic loc R P W
    ∀ {A B C D E G I J : Type}
      [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E] [Fintype G] [Fintype I] [Fintype J]
      [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
      [DecidableEq E] [DecidableEq G] [DecidableEq I] [DecidableEq J]
      (a : Register d P A) (b : Register d (gap P (Z 1)) B)
      (c : Register d (gap (Z 1) (Z 2)) C) (f : Register d (gap (Z 2) (Z 4)) D)
      (g : Register d (gap (Z 4) (Z 6)) E) (k : Register d (gap (Z 6) (Z 8)) G)
      (t : Register d (Z 8)ᶜ (I × J)) (T : Tests d)
      (ρ : Alg d), State ρ →
      let τ := live (chains periodic loc R W V) a b c f g k t ρ
      State τ ∧ rankOne τ ≤ ((h₀:ℝ)^24)⁻¹ +
        constant μ c₀ * (h₀:ℝ)^(degree μ c₀) *
          Real.exp (constant μ c₀ * (1/p) * (Real.log H)^4) *
          testSum p T (μ.β • energy h) ρ U ^ (1/32:ℝ)

/-- Planar rank-one estimate, uniformly in system, reference, shape, basis and state. -/
theorem planar_static (hD : μ.D = 2) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ C₀ ≥ powerMin μ, ∀ c₀ ≥ c₁,
      ∀ᶠ h₀ : ℕ in atTop, LocalLaw μ C₀ c₀ h₀ := by
  obtain ⟨c₁,hc,he⟩ := eventually_choices hD
  refine ⟨c₁,hc,?_⟩
  intro C₀ hC c₀ hc₀
  filter_upwards [he C₀ hC c₀ hc₀] with h₀ hh
  obtain ⟨hl,q⟩ := hh
  intro S _ _ d L periodic loc h R hh V hs P U Z
    A B C D E G I J _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a b c f g k t T ρ hρ
  exact q.local_estimate (chains periodic loc R _ V) a b c f g k t hl hh hρ T
    (piece_enclosure q.valid hs) rfl

end Plane

end Barrier.Shell


