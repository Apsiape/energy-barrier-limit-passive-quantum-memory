import Barrier.Privacy

noncomputable section
open Matrix TwoD
open scoped Classical ComplexOrder MatrixOrder Kronecker
namespace Barrier
set_option linter.unusedSectionVars false
variable {A : Type} [Fintype A] [DecidableEq A]

theorem H_diagonal {f : A → ℂ} (h : State (diagonal f)) :
    H (diagonal f) = ∑ i, Real.negMulLog (f i).re := by
  apply H_of_roots h
  rw [charpoly_diagonal]
  apply Finset.prod_congr rfl
  intro i _
  have hh : 0 ≤ f i := posSemidef_diagonal_iff.mp h.1 i
  have he : ((f i).re : ℂ) = f i := by
    apply Complex.ext
    · rfl
    · exact (Complex.nonneg_iff.mp hh).2
  rw [he]

def matching (u : A → ℂ) (i : A × A) := if i.1 = i.2 then u i.1 else 0

theorem matched_entropy {u : A → ℂ} (h : State (diagonal (matching u))) :
    H (diagonal (matching u)) - H (dropL (diagonal (matching u))) = 0 := by
  have he : dropL (diagonal (matching u)) = diagonal u := by
    ext i j : 1
    by_cases hij : i = j <;> simp [dropL,matching,diagonal_apply,hij]
  have hm := h.right
  rw [he] at hm
  rw [he,H_diagonal h,H_diagonal hm,Fintype.sum_prod_type]
  simp [matching,apply_ite]

theorem decode_entropy {p : A × A → ℂ} (h : State (diagonal p))
    (he : 1 - ∑ i, (p (i,i)).re ≤ 1/16) :
    H (diagonal p) - H (dropL (diagonal p)) ≤ omegaD (Fintype.card A) (1/16) := by
  let u (i : A) := ∑ j, p (i,j)
  let v (i : A) := p (i,i)
  have hp : 0 ≤ p := posSemidef_diagonal_iff.mp h.1
  have hv (i) : v i ≤ u i :=
    Finset.single_le_sum (f := fun j => p (i,j)) (fun j _ => hp _) (Finset.mem_univ i)
  have hm : State (diagonal (matching u)) := by
    constructor
    · apply PosSemidef.diagonal
      intro i
      simp only [matching]
      split
      · exact Finset.sum_nonneg (fun _ _ => hp _)
      · exact le_rfl
    · have ht := h.2
      simp [trace,Fintype.sum_prod_type] at ht
      simpa [trace,Fintype.sum_prod_type,matching,u] using ht
  have h₁ : (diagonal p - diagonal (matching v)).PosSemidef := by
    rw [diagonal_sub]
    apply PosSemidef.diagonal
    rintro ⟨i,j⟩
    simp only [ matching]
    by_cases hij : i = j
    · subst j
      simp [v]
    · simp only [hij, ↓reduceIte,sub_zero]
      exact hp _
  have h₂ : (diagonal (matching u) - diagonal (matching v)).PosSemidef := by
    rw [diagonal_sub]
    apply PosSemidef.diagonal
    intro i
    simp only [matching]
    split
    · exact sub_nonneg.mpr (hv _)
    · simp
  have hv' := variation_common h hm h₁ h₂
  have ht : (trace (diagonal (matching v))).re = ∑ i, (p (i,i)).re := by
    simp [trace,Fintype.sum_prod_type,matching,v,Complex.re_sum]
  rw [ht] at hv'
  have hh := continuity_first h hm (hv'.trans he)
  rw [matched_entropy hm,sub_zero] at hh
  exact (le_abs_self _).trans hh

end Barrier
