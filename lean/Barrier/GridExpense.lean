import Barrier.GridSelect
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

def spatial (μ : Micro) (h : ℕ) :=
  meanCoeff * remainderTerm μ h ^ (4/9:ℝ) * weightFactor μ

def price (μ : Micro) (C₀ c₀ : ℝ) (h : ℕ) :=
  meanCoeff * largest μ h * multiplier μ C₀ c₀ h ^ (4/9:ℝ)

theorem price_nn (μ : Micro) (C₀ c₀ : ℝ) (h : ℕ) : 0 ≤ price μ C₀ c₀ h := by
  exact mul_nonneg (mul_nonneg meanCoeff_pos.le (size_nn _ _))
    (Real.rpow_nonneg (multiplier_nn μ C₀ c₀ h) _)

def estimate (μ : Micro) (C₀ c₀ : ℝ) (h : ℕ) (Y : ℝ) :=
  let r := Static.radius μ C₀ c₀ (2+h)
  spatial μ h + 2*price μ C₀ c₀ h * ((multiplicity μ r:ℝ)*Y)^(1/72:ℝ)

theorem global_mean (e : Static.Estimate μ C₀ c₀ h) (hs : 300*width c₀ (2+h) ≤ h)
    (G : Layout μ L h (width c₀ (2+h))) (hh : Physical μ L periodic loc H R)
    (T : Tests d) (hρ : State ρ) {Y : ℝ} (hy : 0 ≤ Y)
    (ht : testSum (exponent μ C₀ c₀ (2+h)) T (μ.β • energy H) ρ R ≤ (L:ℝ)^μ.D * Y) :
    G.expense periodic loc R ρ ≤ (L:ℝ)^μ.D * estimate μ C₀ c₀ h Y := by
  let r := Static.radius μ C₀ c₀ (2+h)
  have hb := G.fractional_total periodic loc R r _ T _ _ hy ht
    (by norm_num : (0:ℝ) < 1/72) (by norm_num)
  have hf := mul_le_mul_of_nonneg_left hb (price_nn μ C₀ c₀ h)
  have hr : 0 ≤ remainderTerm μ h := by unfold remainderTerm; positivity
  have hm := mul_le_mul_of_nonneg_left (G.mass hh)
    (mul_nonneg meanCoeff_pos.le (Real.rpow_nonneg hr (4/9:ℝ)))
  unfold expense
  apply (Finset.sum_le_sum fun a _ => split_mean e hh T hρ hs a).trans
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  apply (add_le_add hm hf).trans_eq
  dsimp only [estimate,spatial,r]
  ring

/-- The finite local records and their sum before assembly. -/
theorem common_records (e : Static.Estimate μ C₀ c₀ h) (hs : 300*width c₀ (2+h) ≤ h)
    (G : Layout μ L h (width c₀ (2+h))) (hh : Physical μ L periodic loc H R)
    (T : Tests d) (hρ : State ρ) {Y ε : ℝ} (he : 0 < ε) (hy : 0 ≤ Y)
    (ht : testSum (exponent μ C₀ c₀ (2+h)) T (μ.β • energy H) ρ R ≤ (L:ℝ)^μ.D * Y) :
    ∃ t ∈ Set.Ioc (-1:ℝ) 1, ∃ Q : G.Answers d periodic loc R,
      amount t Q ρ ≤ (L:ℝ)^μ.D * (estimate μ C₀ c₀ h Y + ε) := by
  obtain ⟨t,hu,Q,hq⟩ := G.select periodic loc R hρ he
  refine ⟨t,hu,Q,hq.trans ?_⟩
  rw [mul_add]
  exact add_le_add (global_mean e hs G hh T hρ hy ht) le_rfl

end Layout

end Barrier.Grid


