import Barrier.KrausTest
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder ComplexConjugate
open TwoD TwoD.B
namespace Barrier.Production
open Schatten
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]
  {K H U : Op S} {β t u v T : ℝ} {P : Propagator S} {L : ℝ → SuperC S}

def amplify (A : Type) [Fintype A] [DecidableEq A] (M : SuperC S) : SuperC (A × S) :=
  LinearMap.toContinuousLinearMap {
    toFun := extend M
    map_add' := by
      intro X Y
      ext ⟨a,i⟩ ⟨b,j⟩
      change M (block (X+Y) a b) i j = M (block X a b) i j + M (block Y a b) i j
      rw [show block (X+Y) a b = block X a b + block Y a b from rfl,map_add]
      rfl
    map_smul' := by
      intro c X
      ext ⟨a,i⟩ ⟨b,j⟩
      change M (block (c • X) a b) i j = c * M (block X a b) i j
      rw [show block (c • X) a b = c • block X a b from rfl,map_smul]
      rfl }

theorem joint_kraus (A : Type) [Fintype A] [DecidableEq A] {P : SuperC S} (F : Channel S S)
    (hf : ∀ ρ X, trace (F.act ρ * X) = trace (ρ * P X)) :
    ∃ D : Fin F.count → Op (A × S), (∑ i, (D i)ᴴ * D i = 1) ∧
      ∀ X, extend P X = ∑ i, (D i)ᴴ * X * D i := by
  have he (X : Op S) : P X = ∑ i, (F.K i)ᴴ * X * F.K i := by
    apply Multi.trace_ext
    intro Z
    rw [trace_mul_comm,← hf,Channel.act,Matrix.sum_mul,trace_sum,Matrix.sum_mul,trace_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_assoc,trace_mul_comm (F.K i * Z),← Matrix.mul_assoc]
  refine ⟨fun i => (1:Op A) ⊗ₖ F.K i,?_,?_⟩
  · simp only [conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,Matrix.one_mul]
    rw [show (∑ i, (1:Op A) ⊗ₖ ((F.K i)ᴴ * F.K i)) =
        (1:Op A) ⊗ₖ (∑ i, (F.K i)ᴴ * F.K i) by
      ext; simp [Matrix.sum_apply,kroneckerMap_apply,Finset.mul_sum],F.tp,one_kronecker_one]
  · intro X
    have hm : extend P X =
        ∑ i, extend (fun Y => (F.K i)ᴴ * Y * ((F.K i)ᴴ)ᴴ) X := by
      ext
      simp [extend,he,Matrix.sum_apply]
    rw [hm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Barrier.extend_iso]
    simp only [conjTranspose_kronecker,conjTranspose_one,conjTranspose_conjTranspose]


end Barrier.Production

