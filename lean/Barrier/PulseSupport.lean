import Barrier.PulseFilter
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
open TwoD TwoD.B
namespace Barrier.Thermal
open LightCone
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

variable {y v : ℝ} {h' : Interaction d}


theorem pulse_support (hl : Physical μ L periodic loc h R)
    (hp : P ⊆ R) (hx : Supported d P X) (t : ℝ) :
    Supported d R (pulse (μ.β • energy h) X t) := by
  rw [pulse_filter]
  refine integral_support (integrable_evolve (energy_herm h μ.β) (phase_int t) X) fun s => ?_
  exact support_iff_miss.mpr fun x hx' i j =>
    (support_iff_miss.mp (physical_support hl hp hx s) x hx' i j).smul_left _

theorem cut_support (hl : Physical μ L periodic loc h R)
    (hp : P ⊆ R) (hx : Supported d P X) (hy : |y| ≤ 1/2) :
    Supported d R (cutIntegral y (μ.β • energy h) X) := by
  refine integral_support (pulse_integrable (energy_herm h μ.β) X hy) fun t => ?_
  exact support_iff_miss.mpr fun x hx' i j =>
    (support_iff_miss.mp (pulse_support hl hp hx t) x hx' i j).smul_left _

theorem front_nonneg (b : Bounds) (P : Finset S) (q : ℝ) :
    0 ≤ frontCost b P q := by unfold frontCost; positivity

theorem pulse_cost (hl : Physical μ L periodic loc h R) (hp : P ⊆ R)
    (hne : P.Nonempty) (hx : Supported d P X) (hq : 0 ≤ q) (t : ℝ) :
    let b := uniformBounds μ
    shellCost (balls periodic loc R P) (pulse (μ.β • energy h) X t) q L ≤
      frontCost b P q * Real.exp ((speed b (q+1) μ.r+1)*|t|) * ‖X‖ := by
  intro b
  rw [pulse_filter]
  apply (filtered_localization hl hp hne hx hq (phase_int t) (phase_moment t _)).2.2.trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (phase_price t (speed_nonneg _ _ _)) (front_nonneg _ _ _)) (norm_nonneg _)

theorem pulse_compare (hl : Physical μ L periodic loc h R) (hg : Physical μ L periodic loc h' R)
    (hp : P ⊆ R) (he : agree h h' μ.β (region periodic loc P j ∩ R))
    (hx : Supported d P X) (hq : 0 ≤ q) (hj : 0 ≤ j) (t : ℝ) :
    let b := uniformBounds μ
    ‖pulse (μ.β • energy h) X t - pulse (μ.β • energy h') X t‖ ≤
      listCost b P * ‖X‖ * Real.exp ((speed b q μ.r+1+1)*|t|) * Real.exp (-q*j) := by
  intro b
  rw [pulse_filter,pulse_filter]
  apply (filter_difference hl hg hp he hx hq hj (phase_int t) (phase_moment t _)).trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (phase_price t (add_nonneg (speed_nonneg _ _ _) zero_le_one))
    (mul_nonneg (listCost_nonneg _ _) (norm_nonneg _))) (Real.exp_pos _).le

end Barrier.Thermal

