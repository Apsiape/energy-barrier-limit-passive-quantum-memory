import Barrier.RemoteUniform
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
inductive WideTree (R : Finset S) (m : ℕ) (p : ℝ) (K : Alg d) (c : ℝ) :
    Finset S → ℕ → ℕ → Prop
  | leaf {J : Finset S} {l t : ℕ} (inside : J ⊆ R) (charge : J.card ≤ l) :
      WideTree R m p K c J t l
  | node {J P : Finset S} {t k l : ℕ} {ι : Type} (I : Finset ι)
      (F D : ι → Finset S) (U : ι → Finset S)
      (cover : J ⊆ P ∪ I.biUnion F) (inside : P ⊆ R) (charge : P.card+k ≤ l)
      (fan : I.card ≤ m)
      (sep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (U i) (F j))
      (maps : ∀ i ∈ I, Broad.Single (F i) (D i) (U i) (boltz (1/p) K) p c)
      (children : ∀ i ∈ I, WideTree R m p K c (D i) t k) :
      WideTree R m p K c J (t+1) l

end Schatten
end Barrier


