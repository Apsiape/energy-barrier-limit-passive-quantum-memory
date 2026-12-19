import Barrier.PulseRadius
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

open Planar SquareTrace
variable {τ : Type} [Fintype τ] {root : τ → Point μ L}
variable {N w M e : ℕ} {J Q : ℝ} {lines : Finset (Bool × Fin L)}
variable {T : τ → Finset S} {V : τ → Alg d}


variable {A B G A' B' G' : ℝ → Op ι}

variable {A₀ B₀ G₀ : ℝ → Alg d} {C D : ℝ}

variable {K K' : Alg d}

variable {z z' : Point μ L} {Y : Alg d} {u s : ℝ}

variable {A₁ B₁ G₁ : ℝ → Alg d} {C₁ D₁ q₁ q₂ p E F : ℝ}

variable {n : ℕ}

theorem moment_half (hy : |y| ≤ 1/2) (v : ℝ) :
    LightCone.moment volume (lineK y) v ≤ LightCone.moment volume (lineK (1/2)) v := by
  refine integral_mono (cutKernel_moment hy v)
    (cutKernel_moment (by norm_num : |(1/2:ℝ)| ≤ 1/2) v) fun x => ?_
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  rw [lineK,lineK,cutKernel_norm,cutKernel_norm]
  apply div_le_div_of_nonneg_right _ normalizer_pos.le
  rw [Real.exp_le_exp,neg_le_neg_iff]
  apply mul_le_mul_of_nonneg_left _ (Real.cosh_pos _).le
  rw [← Real.cos_abs y]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_gt_three]) hy

theorem local_half (hy : |y| ≤ 1/2) (μ : Micro) (P : Finset S) (q : ℝ) :
    localPrice μ P q y ≤ localPrice μ P q (1/2) :=
  mul_le_mul_of_nonneg_left (moment_half hy _) (by unfold frontCost; positivity)

theorem diff_half (hy : |y| ≤ 1/2) (μ : Micro) (P : Finset S) (q : ℝ) :
    diffPrice μ P q y ≤ diffPrice μ P q (1/2) := by
  unfold diffPrice
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.sqrt_le_sqrt
  exact mul_le_mul (mul_le_mul_of_nonneg_left (moment_half hy _) (listCost_nonneg _ _))
    (local_half hy _ _ _) (price_nonneg _ _ _ _)
    (mul_nonneg (listCost_nonneg _ _) (line_nonneg _ _))

theorem radial_from_balls (hb : P ⊆ Planar.radius periodic loc z e)
    (hs : ∀ n, Supported d (balls periodic loc R P n) (shell (balls periodic loc R P) X n))
    (he : ∑ n ∈ Finset.range (L+1), shell (balls periodic loc R P) X n = X)
    (hq : 0 ≤ q) :
    radial periodic loc z q X ≤
      4*Real.exp ((q+1)*e)*shellCost (balls periodic loc R P) X (q+1) L := by
  apply (radial_le he q _ _ _).trans
  rw [shellCost,Finset.mul_sum]
  refine Finset.sum_le_sum fun n _ => ?_
  apply (radial_atom (support_mono (hs n) (grow_radius hb _)) hq).trans_eq
  rw [Nat.cast_add,mul_add (q+1),Real.exp_add]
  ring

end Barrier.Thermal

