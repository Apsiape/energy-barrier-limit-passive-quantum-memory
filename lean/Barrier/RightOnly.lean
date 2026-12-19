import Barrier.Retention

noncomputable section
open Matrix TwoD Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]

open Filter Topology SquareTrace
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

variable {C D E F : Type} [Fintype C] [Fintype D] [Fintype E] [Fintype F]
  [DecidableEq C] [DecidableEq D] [DecidableEq E] [DecidableEq F]

variable {M : Type} [Fintype M] [DecidableEq M]


variable {q : ℕ}

def atSite (X : Op (Fin q → B)) (i : Fin q) : Op B :=
  Matrix.of fun b b' =>
    ∑ x, if x i = b then X x (Function.update x i b') else 0

theorem matched_right (X : Op (Registers A B q)) (i : Fin q) :
    dropL (matchedPair X i) = atSite (dropL X) i := by
  ext b b'
  simp only [dropL,matchedPair,atSite,of_apply,Fintype.sum_prod_type,Prod.mk.injEq]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  simp [ite_and,Finset.sum_ite_irrel]

def deficit (X : Op (Fin q → B)) := (∑ i, branchH (atSite X i)) - branchH X

theorem deficit_eq (X : Op (Registers A B q)) : rightDeficit X = deficit (dropL X) := by
  simp [rightDeficit,deficit,matched_right]

theorem deficit_steer {U : Type} [Fintype U] [DecidableEq U]
    (X : Op (Chosen A M S U C E q)) (R : Op E) :
    rightDeficit (steer (keepAU X) R) = deficit (steer (dropL X) R) := by
  rw [deficit_eq,steer_trace_left,keepAU_right]

/-- Finite, uniform sampling problem for a classical family of
subnormalized states on copies of one quantum register. -/
def SampleCQ : Prop :=
  ∀ (U : Type) [Fintype U] [DecidableEq U] [Nonempty U] (q : ℕ), 1 ≤ q →
    ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, ∀ (J : Type) [Fintype J] [DecidableEq J]
      (X : J → Op (Fin (q+k) → U)), (∀ z, (X z).PosSemidef) → State (∑ z, X z) →
      ∃ (e : Layout q k) (P : POVM (Fin k → U)),
        (∑ z, ∑ w, deficit (steer ((X z).submatrix (splitRows e U).symm (splitRows e U).symm)
          (P.effect w))) ≤ ε

end Barrier


