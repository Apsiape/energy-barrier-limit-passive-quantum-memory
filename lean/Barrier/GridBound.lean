import Barrier.GridView
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
open TwoD TwoD.B
namespace Barrier.Grid
open Shell Shell.Plane Propagation
set_option linter.unusedSectionVars false
variable {μ : Micro} {L n h w r : ℕ} {periodic : Bool} {x y : Fin L} {i j : Fin n}
  {p q : Point μ L} {V U : Set (Point μ L)} {c b : Bool}

namespace Layout
open Schatten
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S} {H : Interaction d}
  {loc : S → Point μ L} {R : Finset S} {z : S}
variable {G : Layout μ L h w}

open Register RingRecord DoubleCut
variable {ρ : Alg d} {C₀ c₀ : ℝ}

def remainderTerm (μ : Micro) (h : ℕ) := ((h:ℝ)^(4*(μ.D+4)))⁻¹

def multiplier (μ : Micro) (C₀ c₀ : ℝ) (h : ℕ) :=
  let p := exponent μ C₀ c₀ (2+h)
  Static.bound μ C₀ c₀ * (h:ℝ)^(Static.power μ C₀ c₀) *
    Real.exp (Static.bound μ C₀ c₀ * (1/p) * Static.scale μ h)

theorem multiplier_nn (μ : Micro) (C₀ c₀ : ℝ) (h : ℕ) :
    0 ≤ multiplier μ C₀ c₀ h := by
  have := Static.bound_pos μ C₀ c₀
  unfold multiplier
  dsimp only
  positivity

theorem piece_mean (e : Static.Estimate μ C₀ c₀ h)
    (hh : Physical μ L periodic loc H R) (T : Tests d) (hρ : State ρ)
    {G : Layout μ L h (width c₀ (2+h))} (a : G.Block) :
    let p := exponent μ C₀ c₀ (2+h)
    let r := Static.radius μ C₀ c₀ (2+h)
    (∫ t, best (view periodic loc R a ρ) t ∂edgeLaw) ≤ meanCoeff * weight periodic loc R a *
      (remainderTerm μ h ^ (4/9:ℝ) + multiplier μ C₀ c₀ h ^ (4/9:ℝ) *
        testSum p T (μ.β • energy H) ρ (probe periodic loc R r a) ^ (1/72:ℝ)) := by
  intro p r
  obtain ⟨ht,_,hb⟩ := e hh (area a) (valid a) (basic d _) (basic d _) (basic d _)
    (basic d _) (basic d _) (basic d _) (outerRegister periodic loc R a d) T ρ hρ
  exact mean_cost ht (show 0 ≤ remainderTerm μ h by unfold remainderTerm; positivity)
    (multiplier_nn μ C₀ c₀ h) (testSum_nn _ _ _ _ _) hb (record_weight _ _ _ _ hh)

theorem split_mean (e : Static.Estimate μ C₀ c₀ h)
    (hh : Physical μ L periodic loc H R) (T : Tests d) (hρ : State ρ)
    (hs : 300*width c₀ (2+h) ≤ h)
    {G : Layout μ L h (width c₀ (2+h))} (a : G.Block) :
    let p := exponent μ C₀ c₀ (2+h)
    let r := Static.radius μ C₀ c₀ (2+h)
    (∫ t, best (view periodic loc R a ρ) t ∂edgeLaw) ≤
      meanCoeff * remainderTerm μ h ^ (4/9:ℝ) * weight periodic loc R a +
      meanCoeff * largest μ h * multiplier μ C₀ c₀ h ^ (4/9:ℝ) *
        testSum p T (μ.β • energy H) ρ (probe periodic loc R r a) ^ (1/72:ℝ) := by
  intro p r
  apply (piece_mean e hh T hρ a).trans
  rw [mul_add]
  have := meanCoeff_pos
  have := multiplier_nn μ C₀ c₀ h
  have := testSum_nn p T (μ.β • energy H) ρ (probe periodic loc R r a)
  apply add_le_add
  · exact le_of_eq (by ring)
  · rw [← mul_assoc (meanCoeff*weight periodic loc R a)]
    gcongr
    exact upper hs hh a

end Layout

end Barrier.Grid


