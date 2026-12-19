import Barrier.Grid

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

variable {r : ℕ}

def hitTwo (u v : Fin m → Fin r) (i j : Fin m) : ℝ :=
  if i ≠ j ∧ u i = v i ∧ u j = v j then 1 else 0

theorem hitTwo_nonneg (u v : Fin m → Fin r) (i j : Fin m) : 0 ≤ hitTwo u v i j := by
  unfold hitTwo
  split <;> simp

theorem hitTwo_sum (hr : 0 < r) (u : Fin m → Fin r) (i j : Fin m) :
    (∑ v, hitTwo u v i j) ≤ (Fintype.card (Fin m → Fin r) : ℝ) / r^2 := by
  by_cases hij : i = j
  · simp [hitTwo,hij]
    positivity
  let p (k : Fin m) (a : Fin r) : ℝ :=
    if k = i ∨ k = j then if u k = a then 1 else 0 else 1
  have hp (v : Fin m → Fin r) : hitTwo u v i j = ∏ k, p k (v k) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hij,Finset.mem_univ j⟩)]
    rw [Finset.prod_eq_one (fun k hk => by
      have hk' := Finset.mem_erase.mp hk
      simp [p,hk'.1,(Finset.mem_erase.mp hk'.2).1])]
    by_cases hi : u i = v i <;> by_cases hj : u j = v j <;> simp [hitTwo,p,hij,hi,hj]
  simp_rw [hp]
  rw [← Fintype.prod_sum p]
  have he : (Fintype.card (Fin m → Fin r) : ℝ) = ∏ _k : Fin m, (r:ℝ) := by
    simp
  rw [he,le_div_iff₀ (by positivity)]
  have eq (k : Fin m) : (∑ a, p k a) * (if k = i ∨ k = j then (r:ℝ) else 1) = r := by
    by_cases h : k = i ∨ k = j <;> simp [p,h]
  have hprod : (∏ k : Fin m, if k = i ∨ k = j then (r:ℝ) else 1) = (r:ℝ)^2 := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hij,Finset.mem_univ j⟩)]
    rw [Finset.prod_eq_one (fun k hk => by
      have hk' := Finset.mem_erase.mp hk
      simp [hk'.1,(Finset.mem_erase.mp hk'.2).1])]
    simp [sq]
  rw [← hprod,← Finset.prod_mul_distrib]
  exact le_of_eq (Finset.prod_congr rfl fun k _ => eq k)

def clashes (u v : Fin m → Fin r) := ∑ i, ∑ j, hitTwo u v i j

theorem clashes_sum (hr : 0 < r) (u : Fin m → Fin r) :
    (∑ v, clashes u v) ≤ (m:ℝ)^2 * (Fintype.card (Fin m → Fin r) : ℝ) / r^2 := by
  unfold clashes
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _i : Fin m, ∑ _j : Fin m, (Fintype.card (Fin m → Fin r) : ℝ) / r^2 := by
      apply Finset.sum_le_sum
      intro i _
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun j _ => hitTwo_sum hr u i j
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; ring

theorem clashes_nonneg (u v : Fin m → Fin r) : 0 ≤ clashes u v :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hitTwo_nonneg _ _ _ _

theorem clashes_ge (hm : 1 ≤ m) {e f : Layout m n} {u v : Fin m → Fin r}
    (hg : ∀ j k, e (.inl j) = f (.inl k) → j = k ∧ u j = v k) (ha : ¬ Apart e f) :
    1 ≤ clashes u v := by
  unfold Apart at ha
  push Not at ha
  obtain ⟨i,_,a,hi⟩ := ha ⟨0,hm⟩
  obtain ⟨j,hji,b,hj⟩ := ha i
  obtain ⟨rfl,hi'⟩ := hg _ _ hi
  obtain ⟨rfl,hj'⟩ := hg _ _ hj
  calc
    (1:ℝ) = hitTwo u v i j := by simp [hitTwo,hji.symm,hi',hj']
    _ ≤ ∑ k, hitTwo u v i k :=
      Finset.single_le_sum (f := hitTwo u v i) (fun _ _ => hitTwo_nonneg _ _ _ _) (Finset.mem_univ j)
    _ ≤ clashes u v :=
      Finset.single_le_sum (f := fun a => ∑ b, hitTwo u v a b)
        (fun _ _ => Finset.sum_nonneg fun _ _ => hitTwo_nonneg _ _ _ _)
        (Finset.mem_univ i)

end Barrier


