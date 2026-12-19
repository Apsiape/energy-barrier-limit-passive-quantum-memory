import Barrier.RankTrial
import Barrier.PlaneConclusion
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
open TwoD TwoD.B
namespace Barrier
namespace Static
open Shell Shell.Plane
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


open Thermal.Band.PlanarScale
variable {H C₀ c₀ : ℝ} {W N : ℕ} {U : Finset S}


def radius (μ : Micro) (C c H : ℝ) :=
  if μ.D = 2 then testWidth (width c H) H else Resolution.outer μ C c H

def logPower (μ : Micro) := if μ.D = 2 then 4 else 2*μ.D+6

def scale (μ : Micro) (h : ℝ) := h^(μ.D-2) * (Real.log (2+h))^(logPower μ)

def bound (μ : Micro) (C c : ℝ) :=
  if μ.D = 2 then Plane.constant μ c else Resolution.constant μ C c

def power (μ : Micro) (C c : ℝ) :=
  if μ.D = 2 then Plane.degree μ c else Resolution.degree μ C c

theorem bound_pos (μ : Micro) (C c : ℝ) : 0 < bound μ C c := by
  unfold bound
  split
  · exact Plane.constant_pos _ _
  · exact Resolution.constant_pos _ _ _

def Estimate (μ : Micro) (C₀ c₀ : ℝ) (h₀ : ℕ) : Prop :=
  let H : ℝ := 2+h₀
  let W := Plane.width c₀ H
  let p := Plane.exponent μ C₀ c₀ H
  ∀ {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
    {L : ℕ} {periodic : Bool} {loc : S → Point μ L} {h : Interaction d} {R : Finset S},
  Physical μ L periodic loc h R → ∀ (V : Set (Point μ L)), PieceShape μ L W H V →
    let P := occupied loc R V
    let U := tests periodic loc R V (radius μ C₀ c₀ H)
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
      State τ ∧ SchmidtTrial.localCost τ ≤ rankOne τ ∧ rankOne τ ≤ ((h₀:ℝ)^(4*(μ.D+4)))⁻¹ +
        bound μ C₀ c₀ * (h₀:ℝ)^(power μ C₀ c₀) *
          Real.exp (bound μ C₀ c₀ * (1/p) * scale μ h₀) *
          testSum p T (μ.β • energy h) ρ U ^ (1/32:ℝ)



theorem planar (hD : μ.D = 2) {h₀ : ℕ} (q : Plane.LocalLaw μ C₀ c₀ h₀) :
    Estimate μ C₀ c₀ h₀ := by
  intro S _ _ d L periodic loc h R hh V hs P U Z
    A B C D E G I J _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a b c f g k t T ρ hρ τ
  obtain ⟨ht,hb⟩ := q hh V hs a b c f g k t T ρ hρ
  refine ⟨ht,SchmidtTrial.trial ht,?_⟩
  simp only [bound,power,scale,logPower,U,radius,ite_eq_left hD,
    show μ.D-2 = 0 by omega,show 4*(μ.D+4) = 24 by omega,pow_zero,one_mul]
  exact hb

theorem broad (hD : μ.D ≠ 2) {h₀ : ℕ} (q : Resolution.LocalLaw μ C₀ c₀ h₀) :
    Estimate μ C₀ c₀ h₀ := by
  intro S _ _ d L periodic loc h R hh V hs P U Z
    A B C D E G I J _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a b c f g k t T ρ hρ τ
  obtain ⟨ht,hb⟩ := q hh V hs a b c f g k t T ρ hρ
  refine ⟨ht,SchmidtTrial.trial ht,?_⟩
  simp only [bound,power,scale,logPower,U,radius,ite_eq_right hD]
  exact hb

end Static

/-- Theorem C with both printed radii and the rank-dependent minimum. -/
theorem TheoremC (μ : Micro) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ C₀ ≥ Resolution.threshold μ, ∀ c₀ ≥ c₁,
      ∀ᶠ h₀ : ℕ in atTop, Static.Estimate μ C₀ c₀ h₀ := by
  by_cases hD : μ.D = 2
  · obtain ⟨c₁,hc,he⟩ := Shell.Plane.planar_static hD
    refine ⟨c₁,hc,fun C₀ hC c₀ hc₀ => ?_⟩
    exact (he _ ((le_max_left _ _).trans hC) _ hc₀).mono fun _ => Static.planar hD
  · obtain ⟨c₁,hc,he⟩ := Resolution.broad_static μ
    refine ⟨c₁,hc,fun C₀ hC c₀ hc₀ => ?_⟩
    exact (he _ hC _ hc₀).mono fun _ => Static.broad hD

end Barrier


