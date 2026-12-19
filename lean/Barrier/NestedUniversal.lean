import Barrier.NestedLength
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

namespace Growth
open Shell.Rate Multi.Estimates
variable {Z u₀ C Y : ℝ} {q l j : ℕ}

/-- Section 13 on induced blocks. The locality scale is independent of the test. -/
theorem uniform (μ : Micro) (q : ℕ) (C : ℝ) (hc : width μ q ≤ c) :
    ∀ᶠ Y : ℝ in atTop, let w := ⌈c*Real.log Y⌉₊
      let k := moment μ w
      ∀ {S : Type} [Fintype S] [DecidableEq S] {d : Sites S} {n : ℕ}
      {periodic : Bool} {loc : S → Point μ n} {ℓ : S → ℕ} {h : Interaction d}
      {Q : Finset S} {W : Alg d},
      LocalBounds μ n periodic loc h →
      Lipschitz periodic loc Finset.univ ℓ → (Fintype.card S:ℝ) ≤ C * Y^q →
      below Finset.univ ℓ (widthTotal μ q w Y) ⊆ Q → W.PosDef →
      let H := centered h μ.β Finset.univ
      ∃ (I : Type) (_ : Fintype I) (K : I → Alg d),
        Discards (below Finset.univ ℓ 0) Q K ∧
        cost H (Block.dual K W) k ≤ Real.exp 18 * cost H W k := by
  have h₀ := floorRate_pos μ
  filter_upwards [ready μ q C (floorRate μ+1) (by positivity) hc,
    width_limits μ ((width_pos μ q).trans_le hc),eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop (C * sizeRate μ)] with Y ha hb hy hC
  intro w k S iS dS d n periodic loc ℓ h Q W hh hl hn hQ hw
  have hr : ((Finset.univ : Finset S).card:ℝ) ≤ C * Y^q := by rwa [Finset.card_univ]
  have hz : 1 ≤ (w:ℝ) := μ.range_ge.trans hb.1
  obtain ⟨h₁,h₂⟩ := moments (μ := μ) (k := k) hz (Nat.le_ceil _)
  have hu := ha k h₁ h₂ (moment_le μ hz) Finset.univ hr
  have hk := (hu.radius _ (Finset.Subset.refl _)).moment
  have hy' := zero_lt_one.trans_le hy
  exact level_test (physical_all hh) (block_card hh) hl hu
    (j := length q k Y) hQ hw (pow_pos hy' (q+1))
    (large_enough (physical_all hh) hy hC hr hk) (Nat.le_ceil _)

end Growth

end Barrier.Nested


