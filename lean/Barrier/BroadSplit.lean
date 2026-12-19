import Barrier.BroadPieces
noncomputable section
open Matrix TwoD TwoD.B Set MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier.Broad
open Idle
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
variable {Z : Alg d} {F : Finset S}

variable {ι : Type} {core reach box : ι → Finset S}
variable {β : ℝ} {h : Interaction d} {b₀ : Bounds} {n : ℕ}

/-- A split with a map selected separately on each intermediate input. -/
theorem split_bound (hp : 1 < p) (hh : Bounded b₀ β h)
    (hs : 1/p ≤ 1/2) (ht : 1/p ≤ s₀ b₀) (P : Finset S) (hn : ∀ x ∈ P, d.dim x ≤ n)
    (T : Tests d) (M : Alg d) (hc : 0 ≤ c)
    (E : Finset ι) (hJ : Q ⊆ P ∪ E.biUnion core)
    (hd : ∀ i ∈ E, ∀ j ∈ E, i ≠ j → Disjoint (box i) (core j))
    (hl : ∀ i ∈ E, Single (core i) (reach i) (box i) (boltz (1/p) (β • energy h)) p c) :
    let H := β • energy h
    let a := averageFactor b₀ p P
    avoid p H Q M ≤ (1+a)*((n : ℝ)^3 * Real.sqrt P.card * patchCost p T H P M *
      Real.exp (24 * siteCost b₀ P * (1/p))) +
      a * ((1+c)^E.card * ∑ i ∈ E, avoid p H (reach i) M) := by
  obtain ⟨N,hN,he⟩ := piece_bound hp hc M E hd hl
  apply (avoid_le _ _ _ _ (averaged_union P E hN hJ)).trans
  apply (after_average hp hh hs ht P M N).trans
  have ha := zero_le_one.trans (averageFactor_one b₀ hp P)
  exact add_le_add (mul_le_mul_of_nonneg_left (patch_exchange hp hh ht P hn T M) (by positivity))
    (mul_le_mul_of_nonneg_left he ha)

end Barrier.Broad


