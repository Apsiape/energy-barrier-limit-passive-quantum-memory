import Barrier.TapCosts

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


namespace Assembly.Tap
open RingRecord

variable {X P R W T Z : Type} [Fintype X] [Fintype P] [Fintype R] [Fintype W] [Fintype T]
  [Fintype Z] [DecidableEq X] [DecidableEq P] [DecidableEq R] [DecidableEq W]
  [DecidableEq T] [DecidableEq Z]


open DoubleCut MeasureTheory



theorem contract (K : Op E) (M : E → E → ℂ) (e : F × S × A ≃ E)
    (U : Op S) (V : Op F)
    (he : ∀ i j s r a b, K (e (i,s,a)) (e (j,r,b)) = if a = b then U s r * V i j else 0) :
    (∑ x, ∑ y, K x y * M y x) =
      ∑ i, ∑ j, V i j * ∑ s, ∑ r, U s r * ∑ a, M (e (j,r,a)) (e (i,s,a)) := by
  rw [← Equiv.sum_comp e (fun x => ∑ y, K x y * M y x)]
  have hx (x) : ∑ y, K x y * M y x = ∑ y, K x (e y) * M (e y) x :=
    (Equiv.sum_comp e (fun y => K x y * M y x)).symm
  simp_rw [hx]
  simp only [Fintype.sum_prod_type,he,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true,
    Finset.mul_sum]
  rw [sum_five,sum_five]
  let k : F × S × A × F × S ≃ F × F × S × S × A :=
    ⟨fun ⟨i,s,a,j,r⟩ => (i,j,s,r,a),fun ⟨i,j,s,r,a⟩ => (i,s,a,j,r),fun _ => rfl,fun _ => rfl⟩
  apply Fintype.sum_equiv k
  rintro ⟨i,s,a,j,r⟩
  change U s r * V i j * M (e (j,r,a)) (e (i,s,a)) =
    V i j * (U s r * M (e (j,r,a)) (e (i,s,a)))
  ring

def primeOrder (A R S W T F : Type) : F × S × Idle A R W T ≃ Live A R S W T F where
  toFun x := fromPrime x.2.2 x.2.1 x.1
  invFun x := (x.2.2.2.2.2,x.2.2.1,x.2.2.2.2.1,(x.1,x.2.1),x.2.2.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

def patchOrder (A R S W T F : Type) : Patch A R S W T × F ≃ Live A R S W T F where
  toFun x := fromPatch x.1 x.2
  invFun x := ((((x.1,x.2.1),x.2.2.1),x.2.2.2.1,x.2.2.2.2.1),x.2.2.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

end Assembly.Tap
end Barrier


