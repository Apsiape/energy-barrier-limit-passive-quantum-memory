import Barrier.InducedTest
noncomputable section
open Matrix TwoD TwoD.B Set MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier.Induced
open Broad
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

open Example Thermal.Band
variable {Z : Alg d} {F : Finset S}
variable {μ : Micro} {n : ℕ} {loc : S → Point μ n} {periodic : Bool}
variable {ℓ : S → ℕ} {h : Interaction d}

open Nested Nested.Growth Multi.Estimates

/-- The polynomial-size condition concerns only the isolated block.
All other sites, including inactive references, are unrestricted. -/
theorem uniform_test (μ : Micro) (q : ℕ) (C : ℝ) (hc : Growth.width μ q ≤ c) :
    ∀ᶠ Y : ℝ in atTop, let w := ⌈c*Real.log Y⌉₊
      let k := moment μ w
      ∀ {S : Type} [Fintype S] [DecidableEq S] {d : Sites S} {n : ℕ}
      {periodic : Bool} {loc : S → Point μ n} {ℓ : S → ℕ} {h : Interaction d}
      {R Q F : Finset S},
      Physical μ n periodic loc h R → Lipschitz periodic loc R ℓ →
      (F.card:ℝ) ≤ C * Y^q → F ⊆ R → below R ℓ 0 ⊆ F →
      below R ℓ (widthTotal μ q w Y) ⊆ Q → 1 < (k:ℝ) →
      TestBound (below R ℓ 0) Q F (boltz (1/(2*k)) (centered h μ.β F)) k (Real.exp 18) := by
  filter_upwards [Growth.uniform μ q C hc] with Y he
  intro w k S iS dS d n periodic loc ℓ h R Q F hh hl hn hf hp hQ hm
  apply lift_test hm hp
  intro X hx
  have hl' : Lipschitz periodic (fun x : ↥F => loc x.val) Finset.univ
      (fun x : ↥F => ℓ x.val) :=
    fun x _ y _ => hl _ (hf x.property) _ (hf y.property)
  have hn' : (Fintype.card ↥F:ℝ) ≤ C * Y^q := by simpa only [Fintype.card_coe] using hn
  have hu : below Finset.univ (fun x : ↥F => ℓ x.val) (widthTotal μ q w Y) ⊆ part F Q := by
    rw [part_below hf]
    exact fun _ hx => mem_part.mpr (hQ (mem_part.mp hx))
  have ht := he (local_bounds hh hf) hl' hn' hu hx
  rw [part_below hf] at ht
  exact ht

end Barrier.Induced


