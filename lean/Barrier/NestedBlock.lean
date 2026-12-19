import Barrier.NestedStep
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

/-- Uniform block test for an arbitrary nested family of level sets.
The estimate includes repeated cores, including a saturated block. -/
theorem level_test (hh : Physical μ n periodic loc h R)
    (hd : (Fintype.card (Config d):ℝ) ≤ Real.exp (regionSize (uniformBounds μ) R))
    (hl : Lipschitz periodic loc R ℓ) (hs : Ready μ R w k)
    (hq : below R ℓ (j*(100*w)) ⊆ Q) (hw : W.PosDef)
    (hb : 0 < b) (hn : 4*(1/(2*(k:ℝ)))*‖centered h μ.β R‖ ≤ b)
    (hj : ((k:ℝ)+1)*Real.log b ≤ j) :
    let H := centered h μ.β R
    ∃ (I : Type) (_ : Fintype I) (K : I → Alg d),
      Discards (below R ℓ 0) Q K ∧ cost H (Block.dual K W) k ≤ Real.exp 18 * cost H W k := by
  intro H
  let A (i : ℕ) := below R ℓ (min i j * (100*w))
  have ha (i : ℕ) : A i ⊆ Q :=
    (below_mono R ℓ (Nat.mul_le_mul_right _ (min_le_right i j))).trans hq
  have hr (i : ℕ) (_ : i < j) : A i ⊆ A (i+1) :=
    below_mono R ℓ (Nat.mul_le_mul_right _ (min_le_min_right _ (Nat.le_succ i)))
  have he (i : ℕ) (hi : i < j) (Φ Ψ : ChannelSpace d) (ho : Optimal (A i) Q H W k Φ)
      (ho' : Optimal (A (i+1)) Q H W k Ψ) : PairBound (A i) Q H W k Φ Ψ := by
    have hh' := ha (i+1)
    simp only [A,min_eq_left hi.le,min_eq_left (show i+1 ≤ j from hi),Nat.succ_mul i] at ho ho' hh' ⊢
    exact pair_bound hh hd hl hs hh' hw ho ho'
  have h₀ : A 0 = below R ℓ 0 := by simp [A]
  rw [← h₀]
  exact block_test (centered_herm _ _ _) hw (hs.radius R (Finset.Subset.refl R)).moment
    A j ha hr hb hn hj he

end Barrier.Nested


