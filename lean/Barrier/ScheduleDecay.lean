import Barrier.ScheduleDepth
noncomputable section
open Matrix MeasureTheory Filter Topology NormedSpace
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
open TwoD TwoD.B
namespace Barrier.Block
open Propagation Schatten SquareTrace
set_option linter.unusedSectionVars false
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S} {h : Interaction d}
variable {P Q X F : Finset S} {A B T V : Alg d} {a : Bounds} {β u v c b r t : ℝ}
variable {φ : Alg d →L[ℂ] ℂ} {n k : ℕ}

open Thermal Thermal.Band Thermal.Visible LightCone
variable {μ : Micro} {L : ℕ} {periodic : Bool} {loc : S → Point μ L}
variable {R : Finset S} {ℓ : S → ℕ} {w m : ℕ} {i l : Fin h.count}
variable {I J : Finset (Fin h.count)}

open Schedule

def limitRate (a : Bounds) (N : ℕ) (r T : ℝ) :=
  coefficient a * (N:ℝ) * T^2 * Real.exp (velocity a*T-r)

theorem rate_le {f : S → ℝ} (h : ∀ x ∈ X, f x ≤ Real.exp (-r))
    (hn : X.card ≤ n) (ht : 0 ≤ t) :
    Propagation.rate a X f t*t ≤ limitRate a n r t := by
  have he : ∑ x ∈ X, f x ≤ (n:ℝ) * Real.exp (-r) := by
    apply (Finset.sum_le_sum h).trans
    rw [Finset.sum_const,nsmul_eq_mul]
    gcongr
  have hv := velocity_pos a
  have hc := Propagation.coefficient_pos a
  rw [Propagation.rate,← Propagation.coefficient]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by positivity)) ht).trans_eq
  rw [limitRate,sub_eq_add_neg,Real.exp_add]
  ring

theorem elapsed_bound {s : ℝ} (hs : 0 ≤ s) (hs' : 2*s ≤ 1)
    (hu : |u| ≤ b) (ht : |t| ≤ b) :
    0 ≤ elapsed s u t ∧ elapsed s u t ≤ 4*b := by
  unfold elapsed duration
  refine ⟨by positivity,?_⟩
  have h₁ : |2*s| ≤ 1 := by rw [abs_of_nonneg (by positivity)]; exact hs'
  have h₂ : |1-2*s| ≤ 1 := by rw [abs_of_nonneg (by linarith)]; linarith
  have h₃ : |-2*s| ≤ 1 := by rw [neg_mul,abs_neg]; exact h₁
  rw [abs_mul,abs_mul (1-2*s),abs_mul (-2*s)]
  linarith [abs_add_le u t, mul_le_of_le_one_left (abs_nonneg (u+t)) h₁,
    mul_le_of_le_one_left (abs_nonneg t) h₂, mul_le_of_le_one_left (abs_nonneg u) h₃]

end Barrier.Block


