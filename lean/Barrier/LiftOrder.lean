import Barrier.StripFlow

noncomputable section
open Matrix TwoD Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]

def onAS (B : Type) [Fintype B] [DecidableEq B] :
    Op (A × S) →⋆ₐ[ℂ] Op (A × S × B) :=
  (QIT.reindexHom (Equiv.prodAssoc A S B).symm).comp QIT.kronOne

def onSB (A : Type) [Fintype A] [DecidableEq A] :
    Op (S × B) →⋆ₐ[ℂ] Op (A × S × B) := QIT.oneKron

def onS (A B : Type) [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] :
    Op S →⋆ₐ[ℂ] Op (A × S × B) := (onAS B).comp QIT.oneKron

theorem trace_onAS (ρ : Op (A × S × B)) (X : Op (A × S)) :
    trace (ρ * onAS B X) = trace (leftTwo ρ * X) := by
  have he : onAS B X = (X ⊗ₖ (1 : Op B)).submatrix
      (Equiv.prodAssoc A S B).symm (Equiv.prodAssoc A S B).symm := rfl
  rw [he,← QIT.trace_submatrix_equiv' _ (Equiv.prodAssoc A S B),
    ← submatrix_mul_equiv _ _ (Equiv.prodAssoc A S B) (Equiv.prodAssoc A S B)
      (Equiv.prodAssoc A S B)]
  exact QIT.trace_mul_kronecker_one _ _

theorem trace_onSB (ρ : Op (A × S × B)) (X : Op (S × B)) :
    trace (ρ * onSB A X) = trace (dropL ρ * X) := QIT.trace_mul_one_kronecker ρ X

theorem trace_onS (ρ : Op (A × S × B)) (X : Op S) :
    trace (ρ * onS A B X) = trace (dropR (dropL ρ) * X) := by
  change trace (ρ * onAS B ((1 : Op A) ⊗ₖ X)) = _
  rw [trace_onAS,QIT.trace_mul_one_kronecker]
  exact congrArg (fun M => trace (M * X)) (QIT.ptrL_margAB ρ)

theorem adj_map (φ : Op A →⋆ₐ[ℂ] Op B) (X : Op A) : (φ X)ᴴ = φ Xᴴ :=
  (map_star φ X).symm

theorem trace_overlap (X : Op (S × B)) (T U : Op S) (Y : Op (A × S)) :
    trace (onSB A X * onS A B T * onAS B Y * onS A B U) =
      trace (dropL Y * (U * dropR X * T)) := by
  change trace (onSB A X * onAS B (QIT.oneKron T) * onAS B Y *
    onAS B (QIT.oneKron U)) = _
  rw [Matrix.mul_assoc,Matrix.mul_assoc,← map_mul,← map_mul,trace_onAS]
  have e : leftTwo (onSB A X) = QIT.oneKron (X := A) (dropR X) := QIT.margAB_oneKron X
  rw [e,← Matrix.mul_assoc,← map_mul,trace_mul_comm,
    Matrix.mul_assoc,← map_mul,← Matrix.mul_assoc]
  exact QIT.trace_mul_one_kronecker Y (U * dropR X * T)

end Barrier


