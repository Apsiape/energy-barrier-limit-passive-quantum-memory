import Barrier.TreeStep
noncomputable section
open Matrix TwoD Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]


open SquareTrace
namespace Schatten
variable {p q : ℝ} {X Y : Op A}

open TwoD.B Thermal Thermal.Visible
variable {d : Sites S} {P Q R J : Finset S} {b : Bounds} {β s c : ℝ} {h : Interaction d}
variable {K M N : Alg d} {n : ℕ}

/-- A subdivision certificate records the maximum depth and the sum of
averaged site counts along any one branch. It is independent of the state. -/
inductive PartitionTree (R : Finset S) (m : ℕ) (p : ℝ) (K : Alg d) (c : ℝ) :
    Finset S → ℕ → ℕ → Prop
  | leaf {J : Finset S} {l t : ℕ} (inside : J ⊆ R) (charge : J.card ≤ l) :
      PartitionTree R m p K c J t l
  | node {J P : Finset S} {t k l : ℕ} {ι : Type} (I : Finset ι)
      (F D : ι → Finset S) (Λ : ι → Alg d →L[ℂ] Alg d)
      (cover : J ⊆ P ∪ I.biUnion F) (inside : P ⊆ R) (charge : P.card+k ≤ l)
      (fan : I.card ≤ m) (sub : ∀ i ∈ I, F i ⊆ D i)
      (sep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (D i) (D j))
      (maps : ∀ i ∈ I, Removes (F i) (D i) p (1/p) K c (Λ i))
      (children : ∀ i ∈ I, PartitionTree R m p K c (D i) t k) :
      PartitionTree R m p K c J (t+1) l

end Schatten
end Barrier


