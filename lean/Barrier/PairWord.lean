import Barrier.Iterate

noncomputable section
open Matrix TwoD Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]

open Filter Topology SquareTrace
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

variable {m n : ℕ} {τ : Op (Registers A B m)} {η : Op (A × B)}

def zipReg (A B : Type) (m : ℕ) : Registers A B m ≃ (Fin m → A × B) :=
  (Equiv.arrowProdEquivProdArrow _ (fun _ => A) (fun _ => B)).symm

def pairWord (X : Fin m → Op (A × B)) : Op (Registers A B m) :=
  (tensorWord X).submatrix (zipReg A B m) (zipReg A B m)

theorem pairWord_apply (X : Fin m → Op (A × B)) (x y : Registers A B m) :
    pairWord X x y = ∏ i, X i (x.1 i,x.2 i) (y.1 i,y.2 i) := rfl

theorem pairWord_mul (X Y : Fin m → Op (A × B)) :
    pairWord X * pairWord Y = pairWord (fun i => X i * Y i) := by
  rw [pairWord,pairWord,pairWord,submatrix_mul_equiv,tensorWord_mul]

theorem pairWord_adj (X : Fin m → Op (A × B)) :
    (pairWord X)ᴴ = pairWord (fun i => (X i)ᴴ) := by
  rw [pairWord,pairWord,conjTranspose_submatrix,tensorWord_adj]

theorem pairWord_one : pairWord (fun _ : Fin m => (1 : Op (A × B))) = 1 := by
  rw [pairWord,tensorWord_one]
  exact map_one (QIT.reindexHom (zipReg A B m))

theorem trace_pairWord (X : Fin m → Op (A × B)) :
    trace (pairWord X) = ∏ i, trace (X i) := by
  rw [pairWord,QIT.trace_submatrix_equiv']
  exact (Fintype.prod_sum (fun i x => X i x x)).symm

theorem copies_word (η : Op (A × B)) (m : ℕ) :
    copies η m = pairWord (fun _ : Fin m => η) := rfl

theorem pairWord_single (x y : Registers A B m) :
    pairWord (fun i => Matrix.single (x.1 i,x.2 i) (y.1 i,y.2 i) (1:ℂ)) =
      Matrix.single x y 1 := by
  ext u v
  rw [pairWord_apply]
  let e := zipReg A B m
  by_cases h : x = u ∧ y = v
  · obtain ⟨rfl,rfl⟩ := h
    simp
  · have hg : ∃ i, ¬ (e x i = e u i ∧ e y i = e v i) := by
      by_contra! hz
      exact h ⟨e.injective (funext fun i => (hz i).1),e.injective (funext fun i => (hz i).2)⟩
    obtain ⟨i,hi⟩ := hg
    rw [Finset.prod_eq_zero (Finset.mem_univ i)]
    · simp [h]
    · change Matrix.single (e x i) (e y i) (1 : ℂ) (e u i) (e v i) = 0
      simp [hi]

def siteTest (i : Fin m) (T : Op (A × B)) :=
  pairWord (fun j => if j = i then T else 1)

theorem siteTest_mul (i : Fin m) (T R : Op (A × B)) :
    siteTest i T * siteTest i R = siteTest i (T * R) := by
  rw [siteTest,siteTest,siteTest,pairWord_mul]
  congr 1
  funext j
  by_cases h : j = i <;> simp [h]

theorem siteTest_adj (i : Fin m) (T : Op (A × B)) :
    (siteTest i T)ᴴ = siteTest i Tᴴ := by
  rw [siteTest,siteTest,pairWord_adj]
  congr 1
  funext j
  by_cases h : j = i <;> simp [h]

theorem siteTest_apply (i : Fin m) (T : Op (A × B)) (x y : Registers A B m) :
    siteTest i T y x =
      if (Function.update x.1 i (y.1 i),Function.update x.2 i (y.2 i)) = y
      then T (y.1 i,y.2 i) (x.1 i,x.2 i) else 0 := by
  rw [siteTest,pairWord_apply]
  by_cases h : (Function.update x.1 i (y.1 i),Function.update x.2 i (y.2 i)) = y
  · rw [ite_eq_left h]
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hj
      have he := congrArg (fun z : Registers A B m => (z.1 j,z.2 j)) h
      simp [hj] at he
      rw [ite_eq_right hj,he.1,he.2,Matrix.one_apply_eq]
    · simp
  · rw [ite_eq_right h]
    have hg : ∃ j, j ≠ i ∧ (y.1 j,y.2 j) ≠ (x.1 j,x.2 j) := by
      by_contra! hz
      apply h
      apply (zipReg A B m).injective
      funext j
      by_cases hj : j = i
      · subst j
        change (Function.update x.1 i (y.1 i) i,Function.update x.2 i (y.2 i) i) = _
        simp
        rfl
      · change (Function.update x.1 i (y.1 i) j,Function.update x.2 i (y.2 i) j) = _
        rw [Function.update_of_ne hj,Function.update_of_ne hj]
        exact (hz j hj).symm
    obtain ⟨j,hj,he⟩ := hg
    rw [Finset.prod_eq_zero (Finset.mem_univ j)]
    rw [ite_eq_right hj,Matrix.one_apply,ite_eq_right he]

end Barrier


