import Barrier.KimEdges

noncomputable section
open Matrix TwoD Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]

open scoped ComplexConjugate
open SquareTrace
namespace Kim
variable {ρ : Op (A × S × B)}


open Example

theorem tr_left (X : Op (A × S)) (Y : Op S) :
    trace (X * QIT.oneKron Y) = trace (dropL X * Y) := QIT.trace_mul_one_kronecker X Y

theorem tr_right (X : Op (S × B)) (Y : Op S) :
    trace (X * QIT.kronOne Y) = trace (dropR X * Y) := QIT.trace_mul_kronecker_one X Y

theorem gram_left (M : Op (A × S)) (N D : Op S)
    (he : N * dropL (M*Mᴴ) * Nᴴ = 1) :
    hs (QIT.oneKron (X := A) (D*N) * M) = hs D := by
  unfold hs hsSq
  rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc _ (QIT.oneKron _),
    adj_map,← map_mul,trace_mul_comm,Matrix.mul_assoc,trace_mul_comm,tr_left]
  rw [conjTranspose_mul,← Matrix.mul_assoc,← Matrix.mul_assoc,trace_mul_comm _ N,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.mul_assoc,he,Matrix.one_mul]

theorem gram_right (M : Op (S × B)) (N D : Op S)
    (he : Nᴴ * dropR (Mᴴ*M) * N = 1) :
    hs (M * QIT.kronOne (Y := B) (N*D)) = hs D := by
  unfold hs hsSq
  rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Mᴴ M,
    trace_mul_comm,Matrix.mul_assoc,adj_map,← map_mul,tr_right]
  rw [conjTranspose_mul,← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.mul_assoc,
    trace_mul_comm _ Nᴴ,← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.mul_assoc,he,
    Matrix.one_mul,trace_mul_comm]

theorem reduce_left (M X : Op (A × S)) (N : Op S)
    (he : N * dropL (M*Mᴴ) * Nᴴ = 1) :
    hs (N * dropL (M*X)) ≤ hs X := by
  apply hs_test (hs_nn _)
  intro D
  rw [Matrix.mul_assoc,trace_mul_comm,Matrix.mul_assoc]
  rw [← tr_left,trace_mul_comm,← Matrix.mul_assoc]
  apply (cs _ _).trans
  rw [gram_left M N D he,mul_comm]

theorem reduce_right (M X : Op (S × B)) (N : Op S)
    (he : Nᴴ * dropR (Mᴴ*M) * N = 1) :
    hs (dropR (X*M) * N) ≤ hs X := by
  apply hs_test (hs_nn _)
  intro D
  rw [Matrix.mul_assoc]
  rw [← tr_right,Matrix.mul_assoc]
  apply (cs _ _).trans
  rw [gram_right M N D he]

end Kim
end Barrier

