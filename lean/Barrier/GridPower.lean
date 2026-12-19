import Barrier.GridRadius
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
open TwoD TwoD.B
namespace Barrier.Grid
open Shell Shell.Plane Schatten Propagation SquareTrace
set_option linter.unusedSectionVars false
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S} {h : Interaction d}
variable {μ : Micro} {L : ℕ} {periodic : Bool} {loc : S → Point μ L}
variable {R P X Y Q F : Finset S} {w u v : ℝ} {i j m : ℕ} {ρ σ : Alg d}

variable {A B C D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]

variable {E G I J : Type} [Fintype E] [Fintype G] [Fintype I] [Fintype J]
  [DecidableEq E] [DecidableEq G] [DecidableEq I] [DecidableEq J]
variable {Z : ℕ → Finset S} {n : ℕ}
open Register RingRecord DoubleCut


def meanCoeff := Classical.choose mean_record

theorem meanCoeff_pos : 0 < meanCoeff := (Classical.choose_spec mean_record).1

variable {τ : Op (Live (A × B × C) D E G I J)} {a b y : ℝ}

theorem bar_le_rank (ht : State τ) : bar τ ^ (1/4:ℝ) ≤ rankOne τ := by
  have hh : State (regroup τ) := ht.relabel _
  have hb := Real.rpow_nonneg (bar_nonneg ht) (1/4:ℝ)
  have hs : (1:ℝ) ≤ Real.sqrt 2 := by norm_num
  exact (le_mul_of_one_le_left hb hs).trans (le_add_of_nonneg_left
    (fOne_bounds hh.outer.pair).1)

theorem bar_power (ht : State τ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hy : 0 ≤ y)
    (he : rankOne τ ≤ a + b * y ^ (1/32:ℝ)) :
    bar τ ^ (1/9:ℝ) ≤ a^(4/9:ℝ) + b^(4/9:ℝ)*y^(1/72:ℝ) := by
  have h := bar_nonneg ht
  calc
    _ = (bar τ ^ (1/4:ℝ)) ^ (4/9:ℝ) := by rw [← Real.rpow_mul h]; norm_num
    _ ≤ (a + b*y^(1/32:ℝ))^(4/9:ℝ) :=
      Real.rpow_le_rpow (by positivity) ((bar_le_rank ht).trans he) (by norm_num)
    _ ≤ _ := by
      refine (Real.rpow_add_le_add_rpow ha (by positivity) (by norm_num) (by norm_num)).trans_eq ?_
      rw [Real.mul_rpow hb (by positivity),← Real.rpow_mul hy]
      norm_num

theorem mean_cost (ht : State τ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hy : 0 ≤ y)
    (he : rankOne τ ≤ a + b * y ^ (1/32:ℝ)) {v : ℝ}
    (hv : recordSize (A × B × C) D E ≤ v) :
    (∫ t, best τ t ∂edgeLaw) ≤
      meanCoeff*v*(a^(4/9:ℝ) + b^(4/9:ℝ)*y^(1/72:ℝ)) := by
  apply ((Classical.choose_spec mean_record).2 _ _ _ _ _ _ _ τ ht).trans
  have hh := meanCoeff_pos
  exact mul_le_mul (mul_le_mul_of_nonneg_left hv hh.le) (bar_power ht ha hb hy he)
    (Real.rpow_nonneg (bar_nonneg ht) _) (mul_nonneg hh.le ((record_nn _ _ _).trans hv))

end Barrier.Grid


