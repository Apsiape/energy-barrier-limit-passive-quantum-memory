import Barrier.Matched
import Barrier.CutEntropy
import Barrier.Secret

noncomputable section
open Matrix TwoD Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]

variable {I J : Type} [Fintype I] [Fintype J] {θ : Op S}
  {P : A × A → Op S} {Q : B × B → Op S} {U : I → Op S} {V : J → Op S}

variable {n : ℕ}

theorem allPairs_close (h : State θ) (p : Stationary θ P) (q : Stationary θ Q)
    (n : ℕ) (i : Fin n) :
    State (matchedPair (allPairs θ P Q n) i) ∧
    variation (matchedPair (allPairs θ P Q n) i) (pairOut θ P Q)
      ≤ (n:ℝ)^2 * swapCost θ P Q := by
  have hn : 0 ≤ swapCost θ P Q := Real.sqrt_nonneg _
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      rw [outer_marginal]
      have u := p.rowsA n
      have v := q.rowsB n
      refine ⟨separated_state h p q u v,(separated_cost h p q u v).trans ?_⟩
      apply (add_le_add (swapCost_comp h p u _) (swapCost_rowsA h p Q n)).trans
      apply (add_le_add_left (add_le_add (le_refl _) (swapCost_rows h p q n n)) _).trans
      have he : swapCost θ P (rowB Q n) ≤ n * swapCost θ P Q := by
        rw [swapCost_symm,swapCost_symm θ P Q]
        exact swapCost_rowsB h q P n
      push_cast
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hn]
    | succ i =>
      rw [matched_succ,trim_allPairs p q]
      refine ⟨(ih i).1,(ih i).2.trans ?_⟩
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
        (by exact_mod_cast Nat.le_succ n) _) hn

theorem average_state {ρ : Fin n → Op A} (p : Prior n) (h : ∀ i, State (ρ i)) :
    State (average p ρ) := by
  rw [← cq_dropL]
  exact (cq_state p h).right

theorem average_bound {σ : Op A} {ρ : Fin n → Op A} (p : Prior n)
    (h : ∀ i, State (ρ i)) (g : State σ) {b : ℝ} (hb : ∀ i, variation (ρ i) σ ≤ b) :
    variation (average p ρ) σ ≤ b := by
  have hx := (average_state p h).1.isHermitian.sub g.1.isHermitian
  obtain ⟨U,hu,he⟩ := SquareTrace.hermTrace_witness hx
  have hd : average p ρ - σ = ∑ i, p.p i • (ρ i - σ) := by
    simp only [average,smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,p.norm,one_smul]
  rw [variation,traceNorm_herm hx,← he,SquareTrace.mass,hd,Matrix.sum_mul,trace_sum,
    Complex.re_sum,div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
  calc
    _ ≤ ∑ i, p.p i * (b * 2) := by
      apply Finset.sum_le_sum
      intro i _
      rw [Matrix.smul_mul,trace_smul,Complex.real_smul,Complex.re_ofReal_mul]
      apply mul_le_mul_of_nonneg_left _ (p.nonneg i)
      apply (le_abs_self _).trans
      apply (traceNorm_test ((h i).1.isHermitian.sub g.1.isHermitian) hu.2).trans
      exact (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mp (hb i)
    _ = _ := by rw [← Finset.sum_mul,p.norm,one_mul]

theorem average_pair (p : Prior n) (ρ : Fin n → Op (Registers A B n)) (i : Fin n) :
    matchedPair (average p ρ) i = average p (fun j => matchedPair (ρ j) i) := by
  ext x y
  simp only [average,matchedPair,of_apply,Matrix.sum_apply,Matrix.smul_apply,
    Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : (a.1 i,a.2 i) = x <;> simp [ha]

end Barrier


