import Barrier.WeakLaw

noncomputable section
open Matrix TwoD Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]

open Filter Topology SquareTrace
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def tensorWord {n : ℕ} (X : Fin n → Op A) : Op (Fin n → A) :=
  Matrix.of fun a b => ∏ k, X k (a k) (b k)

theorem tensorWord_mul {n : ℕ} (X Y : Fin n → Op A) :
    tensorWord (fun k => X k * Y k) = tensorWord X * tensorWord Y := by
  ext i j
  simp only [tensorWord,of_apply,Matrix.mul_apply,← Finset.prod_mul_distrib]
  exact Fintype.prod_sum (fun k a => X k (i k) a * Y k a (j k))

theorem tensorWord_adj {n : ℕ} (X : Fin n → Op A) :
    tensorWord (fun k => (X k)ᴴ) = (tensorWord X)ᴴ := by
  ext i j
  simp only [tensorWord,of_apply,conjTranspose_apply,star_prod]

theorem tensorWord_diag {n : ℕ} (p : Fin n → A → ℝ) :
    tensorWord (fun k => realDiag (p k)) = realDiag (fun a => ∏ k, p k (a k)) := by
  ext a b
  by_cases he : a = b
  · subst b; simp [tensorWord,realDiag]
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp he
    rw [tensorWord,of_apply,Finset.prod_eq_zero (Finset.mem_univ i)]
    · simp [realDiag,he]
    · simp [realDiag,hi]

theorem tensorWord_one (n : ℕ) : tensorWord (fun _ : Fin n => (1 : Op A)) = 1 := by
  simpa [realDiag] using tensorWord_diag (fun (_ : Fin n) (_ : A) => 1)

def tensorUnitary {n : ℕ} (U : Fin n → Matrix.unitaryGroup A ℂ) :
    Matrix.unitaryGroup (Fin n → A) ℂ :=
  ⟨tensorWord (fun k => U k), by
    constructor
    · rw [star_eq_conjTranspose,← tensorWord_adj,← tensorWord_mul]
      simp only [show ∀ k, (U k : Op A)ᴴ * (U k : Op A) = 1 from fun k => (U k).property.1,
        tensorWord_one]
    · rw [star_eq_conjTranspose,← tensorWord_adj,← tensorWord_mul]
      simp only [show ∀ k, (U k : Op A) * (U k : Op A)ᴴ = 1 from fun k => (U k).property.2,
        tensorWord_one]⟩

theorem rotate_word {n : ℕ} (U : Fin n → Matrix.unitaryGroup A ℂ) (X : Fin n → Op A) :
    rotate (tensorUnitary U) (tensorWord X) = tensorWord (fun i => rotate (U i) (X i)) := by
  simp only [rotate,Unitary.conjStarAlgAut_star_apply,star_eq_conjTranspose,tensorWord_mul,
    tensorWord_adj,tensorUnitary]

theorem threshold_effect {ρ : Op A} (U : Matrix.unitaryGroup A ℂ) (p : A → ℝ)
    (h : rotate U ρ = realDiag p) (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1)
    {r : ℝ} (hr : 0 ≤ r) :
    ∃ T : Op A, (0 ≤ T ∧ T ≤ 1 ∧ mass T ≤ r) ∧
      mass (ρ * (1-T)) = ∑ i, if r * p i < 1 then p i else 0 := by
  let f := fun i => if r * p i < 1 then (0:ℝ) else 1
  let T := (U : Op A) * realDiag f * (U : Op A)ᴴ
  have he : rotate U T = realDiag f := by
    rw [rotate,Unitary.conjStarAlgAut_star_apply,star_eq_conjTranspose]
    unfold T
    simp only [Matrix.mul_assoc, show (U : Op A)ᴴ * (U : Op A) = 1 from U.property.1,Matrix.mul_one]
    rw [← Matrix.mul_assoc,show (U : Op A)ᴴ * (U : Op A) = 1 from U.property.1,Matrix.one_mul]
  have hn (i) : f i ∈ Icc (0:ℝ) 1 := by unfold f; split <;> simp
  have hd : 0 ≤ realDiag f := (PosSemidef.diagonal (fun i =>
    Complex.nonneg_iff.mpr ⟨(hn i).1,rfl⟩)).nonneg
  have hu : realDiag f ≤ 1 := by
    rw [← sub_nonneg]
    have hh : 1 - realDiag f = realDiag (fun i => 1 - f i) := by
      ext i j
      by_cases hi : i = j <;> simp [realDiag,hi]
    rw [hh]
    exact (PosSemidef.diagonal (fun i => Complex.nonneg_iff.mpr ⟨sub_nonneg.mpr (hn i).2,rfl⟩)).nonneg
  refine ⟨T,⟨?_,?_,?_⟩,?_⟩
  · have e := amp_mono (U : Op A) hd
    rw [Matrix.mul_zero,Matrix.zero_mul] at e
    exact e
  · have e := amp_mono (U : Op A) hu
    rw [Matrix.mul_one,show (U : Op A) * (U : Op A)ᴴ = 1 from U.property.2] at e
    exact e
  · rw [← rotate_mass U,he,mass,realDiag,trace_diagonal,Complex.re_sum]
    calc
      _ ≤ ∑ i, r * p i := by
        apply Finset.sum_le_sum
        intro i _
        rw [Complex.ofReal_re]
        unfold f
        split
        · exact mul_nonneg hr (hp i)
        · exact le_of_not_gt (by assumption)
      _ = _ := by rw [← Finset.mul_sum,ht,mul_one]
  · rw [← rotate_mass U,map_mul,h,map_sub,map_one,he,mass,trace,Complex.re_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : r * p i < 1 <;> simp [realDiag,diagonal_mul,f,hi]

end Barrier


