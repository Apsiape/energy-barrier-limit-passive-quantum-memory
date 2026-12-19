import Barrier.MeterLast
noncomputable section
open Matrix Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
open TwoD TwoD.B
namespace Barrier.Assembly
open Shell
set_option linter.unusedSectionVars false
variable {A B E F Y Z I : Type} [Fintype A] [Fintype B] [Fintype E] [Fintype F]
  [Fintype Y] [Fintype Z] [Fintype I] [DecidableEq A] [DecidableEq B] [DecidableEq E]
  [DecidableEq F] [DecidableEq Y] [DecidableEq Z] [DecidableEq I]

namespace Table


theorem psd_product (M : Op A) (g : I → Op A) (hM : M.PosSemidef)
    (hg : ∀ i, (g i).PosSemidef) (U : Finset I) :
    (Matrix.of fun a b => M a b * ∏ i ∈ U, g i a b).PosSemidef := by
  induction U using Finset.induction_on with
  | empty => simpa using! hM
  | @insert i U hi ih =>
    have he : (Matrix.of fun a b => M a b * ∏ j ∈ insert i U, g j a b) =
        (Matrix.of fun a b => M a b * ∏ j ∈ U, g j a b) ⊙ g i := by
      ext a b
      simp [Finset.prod_insert hi]
      ring
    rw [he]
    exact ih.hadamard (hg i)

variable {D : I → Type} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]

abbrev Words (P : ∀ i, POVM (D i)) := (i : I) → Fin (P i).count

/-- Product effects on independent registers, with an identity on the unused factor. -/
def parallel (P : ∀ i, POVM (D i)) (r : ∀ i, A → D i) (idle : A → B)
    (h : ∀ a b, idle a = idle b → (∀ i, r i a = r i b) → a = b) :
    Table A (Words P) where
  effect z := Matrix.of fun a b => (if idle a = idle b then (1:ℂ) else 0) *
    ∏ i, (P i).effect (z i) (r i a) (r i b)
  pos z := by
    let M := (1 : Op B).submatrix idle idle
    let g (i : I) := ((P i).effect (z i)).submatrix (r i) (r i)
    have hp : M.PosSemidef := (Matrix.PosSemidef.one.submatrix idle)
    have hg (i) : (g i).PosSemidef := ((P i).pos _).submatrix _
    simpa only [g,M,submatrix_apply,Matrix.one_apply] using psd_product M g hp hg Finset.univ
  complete := by
    ext a b
    simp only [Matrix.sum_apply,of_apply,← Finset.mul_sum]
    rw [← Fintype.prod_sum (fun i j => (P i).effect j (r i a) (r i b))]
    simp only [← Matrix.sum_apply,(P _).complete,Matrix.one_apply]
    by_cases he : a = b
    · subst b
      simp
    rw [ite_eq_right he]
    by_cases hf : idle a = idle b
    · have hm : ¬ ∀ i, r i a = r i b := fun g => he (h _ _ hf g)
      obtain ⟨i,hi⟩ := not_forall.mp hm
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi),mul_zero]
    · simp [hf]

end Table

end Barrier.Assembly


