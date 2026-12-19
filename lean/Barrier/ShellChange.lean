import Barrier.FilterDifference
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


variable {m : ℕ} {ν : Measure ℝ} {f : ℝ → Alg d} {g : ℝ → ℝ}
variable {k : ℝ → ℂ} {H : Alg d}



theorem shell_sub (Z : ℕ → Finset S) (X Y : Alg d) (n : ℕ) :
    shell Z (X-Y) n = shell Z X n - shell Z Y n := by
  rw [← shell_apply,map_sub,shell_apply,shell_apply]

theorem shell_norm (Z : ℕ → Finset S) (X : Alg d) (n : ℕ) :
    ‖shell Z X n‖ ≤ 2*‖X‖ := by
  cases n with
  | zero =>
    apply (avg_norm (Z 0)ᶜ X).trans
    linarith [norm_nonneg X]
  | succ n =>
    rw [two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (avg_norm (Z (n+1))ᶜ X) (avg_norm (Z n)ᶜ X))

theorem shell_nonneg (Z : ℕ → Finset S) (X : Alg d) (q : ℝ) (m : ℕ) :
    0 ≤ shellCost Z X q m :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (norm_nonneg _)

theorem shell_sub_cost (Z : ℕ → Finset S) (X Y : Alg d) (q : ℝ) (m : ℕ) :
    shellCost Z (X-Y) q m ≤ shellCost Z X q m + shellCost Z Y q m := by
  unfold shellCost
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun n _ => ?_
  rw [shell_sub,← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (Real.exp_pos _).le

theorem shell_entry {C : ℝ} (hb : shellCost Z X q m ≤ C) {n : ℕ} (hn : n ≤ m) :
    ‖shell Z X n‖ ≤ C * Real.exp (-q*n) := by
  rw [neg_mul,Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _),mul_comm]
  exact (Finset.single_le_sum (f := fun j : ℕ => Real.exp (q*j)*‖shell Z X j‖)
    (fun _ _ => mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))).trans hb

end Barrier.LightCone

