import Barrier.SchattenPower
import Barrier.LocalExchange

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

open TwoD.B

theorem contract_sub (U V : Op (A × B)) (Z : Op B) :
    contract (U-V) Z = contract U Z - contract V Z := by
  ext i j
  simp [contract,Matrix.sub_mul,dropR,Finset.sum_sub_distrib]

theorem contract_left (U : Op (A × B)) (Z : Op B) (X : Op A) :
    contract ((X ⊗ₖ (1 : Op B)) * U) Z = X * contract U Z := by
  unfold contract
  rw [Matrix.mul_assoc]
  generalize U * ((1 : Op A) ⊗ₖ Z) = D
  ext i j
  simp only [dropR,of_apply,Matrix.mul_apply,Fintype.sum_prod_type,
    kronecker_apply, Matrix.one_apply, mul_ite, mul_zero, mul_one,ite_mul,zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true,Finset.mul_sum]
  rw [Finset.sum_comm]

theorem contract_right (U : Op (A × B)) (Z : Op B) (X : Op A) :
    contract (U * (X ⊗ₖ (1 : Op B))) Z = contract U Z * X := by
  have he : (X ⊗ₖ (1 : Op B)) * ((1 : Op A) ⊗ₖ Z) =
      ((1 : Op A) ⊗ₖ Z) * (X ⊗ₖ (1 : Op B)) := by
    simp [← mul_kronecker_mul]
  unfold contract
  rw [Matrix.mul_assoc,he,← Matrix.mul_assoc]
  generalize U * ((1 : Op A) ⊗ₖ Z) = D
  ext i j
  simp only [dropR,of_apply,Matrix.mul_apply,Fintype.sum_prod_type,kronecker_apply,
    Matrix.one_apply,mul_ite,mul_zero,mul_one,Finset.sum_ite_eq',Finset.mem_univ,
    ite_true,Finset.sum_mul]
  rw [Finset.sum_comm]

theorem contract_product (X : Op A) {Y Z : Op B} (h : trace (Y*Z) = 1) :
    contract (X ⊗ₖ Y) Z = X := by
  change QIT.ptrR ((X ⊗ₖ Y) * ((1 : Op A) ⊗ₖ Z)) = _
  rw [← mul_kronecker_mul,Matrix.mul_one,QIT.ptrR_kronecker,h,one_smul]

variable {d : Sites S} {P : Finset S}

theorem exchange_inside {H : Alg d} (h : Supported d P H) :
    siteSwap d P * ((1 : Alg d) ⊗ₖ H) * siteSwap d P = H ⊗ₖ (1 : Alg d) := by
  have hu : siteSwap d P = siteSwap d Finset.univ * siteSwap d Pᶜ := by
    rw [← Finset.union_compl P,← exchange_union d disjoint_compl_right, Matrix.mul_assoc,
      exchange_sq,Matrix.mul_one]
  have hv : siteSwap d P = siteSwap d Pᶜ * siteSwap d Finset.univ := by
    rw [← Finset.union_compl P,Finset.union_comm,← exchange_union d disjoint_compl_left,← Matrix.mul_assoc,
      exchange_sq,Matrix.one_mul]
  calc
    _ = siteSwap d Finset.univ * siteSwap d Pᶜ * ((1 : Alg d) ⊗ₖ H) *
        (siteSwap d Pᶜ * siteSwap d Finset.univ) := by rw [← hu,← hv]
    _ = _ := by
      rw [Matrix.mul_assoc _ (siteSwap d Pᶜ), (exchange_away h disjoint_compl_left).2.eq,
        ← Matrix.mul_assoc,← Matrix.mul_assoc,
        Matrix.mul_assoc _ (siteSwap d Pᶜ) (siteSwap d Pᶜ),exchange_sq,
        Matrix.mul_one,exchange_all]

theorem exchange_move {H : Alg d} (h : Supported d P H) :
    siteSwap d P * ((1 : Alg d) ⊗ₖ H) = (H ⊗ₖ (1 : Alg d)) * siteSwap d P := by
  rw [← exchange_inside h,Matrix.mul_assoc _ (siteSwap d P),exchange_sq,Matrix.mul_one]

theorem contract_exterior (P : Finset S) (M Z : Alg d) :
    Supported d Pᶜ (contract (siteSwap d P * (M ⊗ₖ (1 : Alg d)) * siteSwap d P) Z) := by
  apply support_iff_miss.mpr
  intro x hx a b
  have ht : Supported d P (unitAt d x a b) := by
    apply support_iff_miss.mpr
    intro y hy c f
    exact unit_comm (x := x) (y := y) (fun e => hy (e ▸ (by simpa using hx : x ∈ P))) a b c f
  have hu := exchange_move ht
  have hv : siteSwap d P * (unitAt d x a b ⊗ₖ (1 : Alg d)) =
      ((1 : Alg d) ⊗ₖ unitAt d x a b) * siteSwap d P := by
    rw [← exchange_inside ht, ← Matrix.mul_assoc,← Matrix.mul_assoc,exchange_sq,Matrix.one_mul]
  show _ * _ = _ * _
  rw [← contract_right,← contract_left,Matrix.mul_assoc _ (siteSwap d P),hv,
    ← Matrix.mul_assoc,Matrix.mul_assoc (siteSwap d P),← mul_kronecker_mul,
    Matrix.mul_one,Matrix.one_mul,← Matrix.mul_assoc _ _ (siteSwap d P),
    ← Matrix.mul_assoc,← hu,Matrix.mul_assoc (siteSwap d P) ((1 : Alg d) ⊗ₖ unitAt d x a b) (M ⊗ₖ (1 : Alg d)),
    ← mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul,Matrix.mul_assoc]

end Schatten
end Barrier

