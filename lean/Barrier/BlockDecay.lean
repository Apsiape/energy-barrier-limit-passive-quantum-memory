import Barrier.BlockChannel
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

def decay (μ : Micro) := Real.log 2 / ((step μ:ℝ)+1)

theorem decay_pos (μ : Micro) : 0 < decay μ :=
  div_pos (Real.log_pos (by norm_num)) (by positivity)

theorem geometric (μ : Micro) (w : ℕ) :
    (1/2:ℝ)^orders μ w ≤ Real.exp (-(decay μ * w)) := by
  have he : (w:ℝ) ≤ (orders μ w:ℝ) * ((step μ:ℝ)+1) := by
    exact_mod_cast (Nat.lt_mul_div_succ w (Nat.succ_pos (step μ))).le.trans_eq
      (Nat.mul_comm _ _)
  rw [one_div, inv_pow,← Real.exp_log (show 0 < (2:ℝ)^orders μ w by positivity),
    Real.log_pow,← Real.exp_neg,Real.exp_le_exp,neg_le_neg_iff,decay,div_mul_eq_mul_div]
  apply (div_le_iff₀ (by positivity)).mpr
  exact (mul_le_mul_of_nonneg_left he (Real.log_pos (by norm_num : (1:ℝ) < 2)).le).trans_eq
    (by ring)

theorem price_le (μ : Micro) (n w : ℕ) :
    price μ n w ≤ n*(8*μ.z*termCost (uniformBounds μ))*Real.exp (-(decay μ * w)) := by
  have := termCost_pos (uniformBounds μ)
  unfold price Circuit.charge
  calc
    _ ≤ ((n*μ.z:ℕ):ℝ)*(8*Real.exp (-(decay μ * w))*termCost (uniformBounds μ)) := by
      gcongr
      exact geometric _ _
    _ = _ := by push_cast; ring

theorem total_norm (hh : Physical μ L periodic loc h R)
    (hi : ∀ i ∈ I, (h.supp i).Nonempty) :
    ‖total h μ.β I‖ ≤ (R.card:ℝ)*μ.z*(uniformBounds μ).J₀ := by
  choose f hf using (show ∀ i : I, (h.supp i.val).Nonempty from fun i => hi _ i.property)
  have hc := roots_card hh R f hf Finset.univ fun i _ => hh.live i (hf i)
  rw [← terms_eq]
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_sum (fun i _ => ((physical_active hh).2 i.val).2)).trans
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc)
    (zero_le_one.trans (uniformBounds μ).hJ)

end Barrier.Block


