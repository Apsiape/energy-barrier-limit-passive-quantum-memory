import Barrier.ShellChange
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



theorem shell_interpolate {C D : ℝ} (hn : ‖X‖ ≤ C * Real.exp (-(2*q)*j))
    (hc : shellCost Z X (2*(q+1)) m ≤ D) :
    shellCost Z X q m ≤ 2*Real.sqrt (2*C*D) * Real.exp (-q*j) := by
  have hD := (shell_nonneg _ _ _ _).trans hc
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hn) (Real.exp_pos _)
  have hs (n : ℕ) (hn' : n ≤ m) : Real.exp (q*n)*‖shell Z X n‖ ≤
      (Real.sqrt (2*C*D)*Real.exp (-q*j)) * Real.exp (-(n:ℝ)) := by
    have h₁ := (shell_norm Z X n).trans (mul_le_mul_of_nonneg_left hn (by norm_num))
    have h₂ := shell_entry hc hn'
    have h₃ := mul_le_mul h₁ h₂ (norm_nonneg _) (by positivity)
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,pow_two ‖_‖]
    apply (mul_le_mul_of_nonneg_left h₃ (sq_nonneg _)).trans_eq
    rw [mul_pow (Real.sqrt _ * _),mul_pow (Real.sqrt _),Real.sq_sqrt (by positivity)]
    simp only [sq (Real.exp _)]
    calc
      _ = 2*C*D * (Real.exp (q*n) * Real.exp (q*n) * Real.exp (-(2*q)*j) *
            Real.exp (-(2*(q+1))*n)) := by ring
      _ = 2*C*D * (Real.exp (-q*j) * Real.exp (-q*j) * Real.exp (-(n:ℝ)) *
            Real.exp (-(n:ℝ))) := by
          simp only [← Real.exp_add]
          congr 2
          ring
      _ = _ := by ring
  refine (Finset.sum_le_sum (s := Finset.range (m+1))
    (fun n hn' => hs n (Nat.le_of_lt_succ (Finset.mem_range.mp hn')))).trans ?_
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (sum_decay _) (by positivity)).trans_eq (by ring)

end Barrier.LightCone

