import Barrier.RealBall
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


/- Shell telescoping adapted from the square-tori LaneB/Shell. -/
def truncate (Z : ℕ → Finset S) (j : ℕ) (X : Alg d) := averageOut (Z j)ᶜ X

theorem trunc_supported (Z : ℕ → Finset S) (j : ℕ) (X : Alg d) :
    Supported d (Z j) (truncate Z j X) := by
  simpa only [compl_compl,truncate] using avg_support (Z j)ᶜ X

def shell (Z : ℕ → Finset S) (X : Alg d) (j : ℕ) :=
  Nat.casesOn (motive := fun _ => Alg d) j (truncate Z 0 X)
    (fun n => truncate Z (n+1) X - truncate Z n X)

theorem shell_supported (hz : Monotone Z) (X : Alg d) (n : ℕ) :
    Supported d (Z n) (shell Z X n) := by
  cases n with
  | zero => exact trunc_supported _ _ _
  | succ n =>
    exact supported_sub (trunc_supported _ _ _)
      (support_mono (trunc_supported _ _ _) (hz (Nat.le_succ n)))

theorem shell_sum (Z : ℕ → Finset S) (X : Alg d) (m : ℕ) :
    ∑ n ∈ Finset.range (m+1), shell Z X n = truncate Z m X := by
  induction m with
  | zero => simp [shell]
  | succ m ih => rw [Finset.sum_range_succ,ih]; exact add_sub_cancel _ _

theorem shell_exact {m : ℕ} (hx : Supported d (Z m) X) :
    ∑ n ∈ Finset.range (m+1), shell Z X n = X := by
  rw [shell_sum]
  exact avg_fixed (by rwa [compl_compl])

theorem shell_bound (s : ℕ → Finset S) (X : Alg d) {C q : ℝ} (hq : 0 ≤ q)
    (h : ∀ j : ℕ, ‖X-truncate s j X‖ ≤ C * Real.exp (-q*j)) (n : ℕ) :
    ‖shell s X (n+1)‖ ≤ 2*C*Real.exp (-q*n) := by
  have hc : 0 ≤ C := by simpa using (norm_nonneg _).trans (h 0)
  change ‖truncate s (n+1) X - truncate s n X‖ ≤ _
  apply (norm_sub_le_norm_sub_add_norm_sub _ X _).trans
  rw [norm_sub_rev _ X]
  apply (add_le_add (h (n+1)) (h n)).trans
  rw [mul_assoc,two_mul]
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_left _ hc
  rw [Real.exp_le_exp, Nat.cast_succ]
  linarith

end Barrier.LightCone


