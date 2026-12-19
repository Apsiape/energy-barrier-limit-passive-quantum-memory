import Barrier.MultiMarginal
noncomputable section
open Matrix TwoD TwoD.B Set MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier.Multi
open SquareTrace Schatten
set_option linter.unusedSectionVars false
variable {A B D : Type} [Fintype A] [Fintype B] [Fintype D]
  [DecidableEq A] [DecidableEq B] [DecidableEq D]
variable {ρ σ τ X Y T U V : Op A} {a b c u v s t p q r : ℝ}
variable {f g : ℝ → Op A}

open Block Propagation
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
variable {H η ξ : Alg d} {B₀ : Block.Circuit d} {m T₀ : ℝ}

open Thermal Thermal.Visible Thermal.Band
variable {μ : Micro} {L : ℕ} {periodic : Bool} {loc : S → Point μ L}
variable {R : Finset S} {ℓ : S → ℕ} {w : ℕ} {h : Interaction d}

def width (μ : Micro) (w : ℕ) := 2*(windowSize μ*w)

theorem width_nn (μ : Micro) (w : ℕ) : 0 ≤ width μ w := by
  have := window_pos μ
  unfold width
  positivity

theorem covers_disk (hh : Physical μ L periodic loc h R) (hl : Lipschitz periodic loc R ℓ)
    (e : Ready μ R.card w s) (hv : v ∈ Icc (-(width μ w)) (width μ w)) :
    Circuit.Close (circuit hh hl e.wide).back (Circuit.point s v)
      (Block.price μ R.card w) (Circuit.radius (uniformBounds μ)) := by
  apply (Block.disk hh hl e.wide e.price_bound _).2
  have h₁ : windowSize μ * (w:ℝ) ≤ (w:ℝ) :=
    mul_le_of_le_one_left (by positivity) (min_le_left _ _)
  have h₂ : |v| ≤ 2*(w:ℝ) :=
    (abs_le.mpr hv).trans (mul_le_mul_of_nonneg_left h₁ (by norm_num))
  apply (Circuit.point_norm _ _).trans
  rw [abs_of_nonneg e.low]
  exact le_trans (by have := e.low; gcongr) e.disk

def expense (μ : Micro) (n w : ℕ) (s m p q : ℝ) :=
  p*translateCost s m (2*width μ w) +
  q*gapCost s m (2*width μ w) (Block.price μ n w) (Circuit.radius (uniformBounds μ))

theorem interval_control (hh : Physical μ L periodic loc h R) (hl : Lipschitz periodic loc R ℓ)
    (e : Ready μ R.card w s) (hη : State η) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hm : ‖μ.β • energy h‖ ≤ m) (hp : 0 < p) (hq : 0 < q)
    (hs : expense μ R.card w s m p q ≤ c) (hc : c ≤ 1/2) :
    let B := circuit hh hl e.wide
    ∃ T, Cover (mean η B.full s ν) T c ∧ ∀ v ∈ Icc (-(width μ w)) (width μ w),
      sqr η (phase B.full s v) ≤ p⁻¹ • T ∧ sqr η (gapPath B s v) ≤ q⁻¹ • T := by
  intro B
  have hk : B.full.IsHermitian := energy_herm _ _
  have ht := neg_le_self (width_nn μ w)
  have he := simultaneous (s := s) (B₀ := B) hη (mean_state hη hk s ν) hk hm
    (Circuit.radius_pos _).le (price_nn _ _ _) ht
    (fun _ hv => covers_disk hh hl e hv) hp hq (u := c)
    (by rw [sub_neg_eq_add,← two_mul]; exact hs) hc
  simpa only [gapPath_eq] using he

end Barrier.Multi


