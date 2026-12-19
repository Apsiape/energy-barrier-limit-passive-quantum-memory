import Barrier.RemotePrice
noncomputable section
open Matrix MeasureTheory Filter Topology NormedSpace
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
open TwoD TwoD.B
namespace Barrier.Remote
open Block Broad
open Propagation Schatten SquareTrace
set_option linter.unusedSectionVars false
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S} {h : Interaction d}
variable {P Q X F : Finset S} {A B T V : Alg d} {a : Bounds} {β u v c b r t : ℝ}
variable {φ : Alg d →L[ℂ] ℂ} {n k : ℕ}

open Thermal Thermal.Band Thermal.Visible LightCone
variable {μ : Micro} {L : ℕ} {periodic : Bool} {loc : S → Point μ L}
variable {R : Finset S} {ℓ : S → ℕ} {w m : ℕ} {i l : Fin h.count}
variable {I J : Finset (Fin h.count)}


open Nested.Growth

def spanWidth (μ : Micro) (q w : ℕ) (Y : ℝ) := w + widthTotal μ q w Y

/-- Removal on any physical subregion with a polynomial-size outer shell.
The same width and bound work throughout a subdivision. -/
theorem uniform (μ : Micro) (q : ℕ) (C : ℝ) (hc : Nested.Growth.width μ q ≤ c) :
    ∀ᶠ Y : ℝ in atTop, let w := ⌈c*Real.log Y⌉₊
      let k := moment μ w
      let m := spanWidth μ q w Y
      ∀ {S : Type} [Fintype S] [DecidableEq S] {d : Sites S} {n : ℕ}
      {periodic : Bool} {loc : S → Point μ n} {ℓ : S → ℕ} {h : Interaction d}
      {R : Finset S},
      Physical μ n periodic loc h R → Lipschitz periodic loc R ℓ →
      ((below R ℓ (47*m)).card:ℝ) ≤ C * Y^q →
      Single (below R ℓ 0) (below R ℓ m) (below R ℓ (47*m))
        (boltz (1/(2*k)) (μ.β • energy h)) (2*k) bill := by
  have h₀ := floorRate_pos μ
  filter_upwards [Induced.uniform_test μ q C hc,
    Nested.Growth.ready μ q C (floorRate μ+1) (by positivity) hc,
    width_limits μ ((Nested.Growth.width_pos μ q).trans_le hc)] with Y ha hb hy
  intro w k m S iS dS d n periodic loc ℓ h R hh hl hn
  have hz : 1 ≤ (w:ℝ) := μ.range_ge.trans hy.1
  obtain ⟨h₁,h₂⟩ := moments (μ := μ) (k := k) hz (Nat.le_ceil _)
  have hu := hb k h₁ h₂ (moment_le μ hz) _ hn
  have hk := (hu.radius _ (Finset.Subset.refl _)).moment
  have hk' : 1 < (k:ℝ) := by exact_mod_cast hk
  obtain ⟨_,_,_,_,he⟩ := hu.recovery
  apply remove hh hl hk' he.thick (Nat.le_add_right _ _) he.ready
  apply ha hh hl _ (Finset.filter_subset _ _) (below_mono _ _ (Nat.zero_le _))
    (below_mono _ _ (Nat.le_add_left _ _)) hk'
  exact (Nat.cast_le.mpr (Finset.card_le_card (below_mono _ _ (show 25*m ≤ 47*m by omega)))).trans hn

theorem span_le {Y : ℝ} (hc : 0 < c) (hy : 1 ≤ Real.log Y)
    (hw : 1 ≤ (⌈c*Real.log Y⌉₊:ℝ)) (μ : Micro) (q : ℕ) :
    (spanWidth μ q ⌈c*Real.log Y⌉₊ Y:ℝ) ≤
      (c+1+totalRate μ q c) * (Real.log Y)^(μ.D+2) := by
  rw [spanWidth,Nat.cast_add,add_mul]
  exact add_le_add ((Nested.Growth.width_le hc hy).trans
    (mul_le_mul_of_nonneg_left (le_self_pow₀ hy (by omega)) (by positivity)))
    (poly_width hc hy hw μ q)

end Barrier.Remote


