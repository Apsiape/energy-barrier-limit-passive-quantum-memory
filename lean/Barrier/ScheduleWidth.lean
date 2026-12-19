import Barrier.ScheduleDecay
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

def windowSize (μ : Micro) := min 1 (μ.r⁻¹ / velocity (uniformBounds μ))

theorem window_pos (μ : Micro) : 0 < windowSize μ := by
  have hr := zero_lt_one.trans_le μ.range_ge
  exact lt_min zero_lt_one (div_pos (by positivity) (velocity_pos _))

def orderPrice (μ : Micro) (n w : ℕ) :=
  coefficient (uniformBounds μ) * (n:ℝ) * (4*(w:ℝ))^2 * Real.exp (-(16*μ.r⁻¹*w))

theorem orderPrice_nn (μ : Micro) (n w : ℕ) : 0 ≤ orderPrice μ n w := by
  have := coefficient_pos (uniformBounds μ)
  unfold orderPrice
  positivity

theorem limit_le {T : ℝ} (ht : 0 ≤ T) (ht' : T ≤ 4*(windowSize μ * w)) :
    limitRate (uniformBounds μ) n (μ.r⁻¹*(20*w)) T ≤ orderPrice μ n w := by
  have hv := velocity_pos (uniformBounds μ)
  have hc := coefficient_pos (uniformBounds μ)
  have h₁ : windowSize μ * (w:ℝ) ≤ (w:ℝ) := mul_le_of_le_one_left (by positivity) (min_le_left _ _)
  have h₂ : velocity (uniformBounds μ)*windowSize μ ≤ μ.r⁻¹ := by
    rw [mul_comm]
    exact (le_div_iff₀ hv).mp (min_le_right _ _)
  have h₃ : velocity (uniformBounds μ)*T ≤ 4*(μ.r⁻¹*w) := by
    apply (mul_le_mul_of_nonneg_left ht' hv.le).trans
    linarith [mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (α := ℝ) w)]
  unfold limitRate orderPrice
  gcongr <;> linarith

def weights (μ : Micro) (R : Finset S) (ℓ : S → ℕ) (w : ℕ) (x : S) :=
  Real.exp (-μ.r⁻¹*levelGap R ℓ w x)

theorem weighted_rate {s : ℝ} (hs : 0 ≤ s) (hs' : 2*s ≤ 1)
    (hu : |u| ≤ windowSize μ*w) (ht : |t| ≤ windowSize μ*w) :
    Propagation.rate (uniformBounds μ) (below R ℓ (10*w)) (weights μ R ℓ w)
      (elapsed s u t)*elapsed s u t ≤ orderPrice μ R.card w := by
  obtain ⟨ha,hb⟩ := elapsed_bound hs hs' hu ht
  apply le_trans _ (limit_le ha hb)
  apply rate_le _ (Finset.card_le_card (Finset.filter_subset _ _)) ha
  intro x hx
  unfold weights
  rw [neg_mul,Real.exp_le_exp,neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_left (level_far hx)
    (inv_nonneg.mpr (zero_le_one.trans μ.range_ge))

end Barrier.Block


