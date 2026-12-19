import Barrier.PhysicalShell
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
open TwoD TwoD.B
namespace Barrier.LightCone
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

open Propagation
variable {h : Interaction d} {P U R : Finset S}
variable {b : Bounds} {r a t q j : ℝ}
variable {μ : Micro} {L : ℕ} {periodic : Bool} {loc : S → Point μ L}


open Schatten
variable {Z : ℕ → Finset S} {X : Alg d}



def shellCost (Z : ℕ → Finset S) (X : Alg d) (q : ℝ) (m : ℕ) :=
  ∑ n ∈ Finset.range (m+1), Real.exp (q*n) * ‖shell Z X n‖

theorem sum_decay (m : ℕ) :
    ∑ n ∈ Finset.range m, Real.exp (-(n:ℝ)) ≤ 2 := by
  suffices h : ∑ n ∈ Finset.range m, Real.exp (-(n:ℝ)) ≤ 2 * (1-Real.exp (-(m:ℝ))) by
    linarith [Real.exp_pos (-(m:ℝ))]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ,Nat.cast_succ,neg_add,Real.exp_add,Real.exp_neg 1]
    have he : (Real.exp 1)⁻¹ ≤ 1/2 := by
      rw [one_div]
      exact (inv_le_inv₀ (Real.exp_pos _) (by norm_num)).mpr
        (by linarith [Real.add_one_le_exp 1])
    linarith [mul_le_mul_of_nonneg_left he (Real.exp_pos (-(m:ℝ))).le]

theorem weighted_shell (Z : ℕ → Finset S) (X : Alg d) {C : ℝ} (hq : 0 ≤ q)
    (h : ∀ j : ℕ, ‖X-truncate Z j X‖ ≤ C * Real.exp (-(q+1)*j)) (m : ℕ) :
    shellCost Z X q m ≤ ‖X‖ + 4 * Real.exp q * C := by
  have hc : 0 ≤ C := by simpa using (norm_nonneg _).trans (h 0)
  have he (n : ℕ) : Real.exp (q*((n+1:ℕ):ℝ))*‖shell Z X (n+1)‖ ≤
      (2*Real.exp q*C)*Real.exp (-(n:ℝ)) := by
    apply (mul_le_mul_of_nonneg_left (shell_bound Z X (by linarith) h n)
      (Real.exp_pos _).le).trans_eq
    rw [mul_left_comm,← Real.exp_add,Nat.cast_succ,
      show q*(n+1:ℝ) + -(q+1)*n = q + -(n:ℝ) by ring,Real.exp_add]
    ring
  rw [shellCost,Finset.sum_range_succ',Nat.cast_zero,mul_zero,Real.exp_zero,one_mul,add_comm]
  refine add_le_add (avg_norm _ _) ((Finset.sum_le_sum (fun n _ => he n)).trans ?_)
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (sum_decay m) (by positivity)).trans_eq (by ring)

end Barrier.LightCone

