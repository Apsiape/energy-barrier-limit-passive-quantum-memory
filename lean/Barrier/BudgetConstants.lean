import Barrier.BudgetPolar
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





open Visible
namespace Band
variable {B : Layout} {I D F G : Finset (Fin h.count)} {β : ℝ} {Y E : Alg d} {Z₀ : Finset S}


variable {z u c ε δ x₀ : ℝ} {g n : ℕ}

def velocity (B : Layout) (μ : Micro) :=
  speed (uniformBounds μ) (B.lossF μ+1+1) μ.r

def widthRatio (B : Layout) (μ : Micro) := 16+8*velocity B μ

def pulseCoeff (B : Layout) (μ : Micro) := (perRoot B μ B.e+1+1) *
  frontCost (uniformBounds μ) (Finset.univ : Finset (Fin (uniformBounds μ).m₀))
    (B.lossF μ+1) * B.J

def gapCoeff := 1-Real.cos (1/2)

theorem gapCoeff_pos : 0 < gapCoeff := by
  have hc := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl (0:ℝ))
    (show (1:ℝ)/2 ≤ Real.pi by linarith [Real.pi_gt_three]) (by norm_num)
  rw [Real.cos_zero] at hc
  exact sub_pos.mpr hc

theorem widthRatio_lb (B : Layout) (μ : Micro) : 16 ≤ widthRatio B μ := by
  have hv : 0 ≤ velocity B μ := speed_nonneg _ _ _
  unfold widthRatio
  linarith

structure Large (B : Layout) (μ : Micro) (x : ℝ) : Prop where
  start : 1 ≤ x
  exp : 16 ≤ Real.exp x
  factor : B.price μ ≤ Real.exp x
  pulse : pulseCoeff B μ ≤ Real.exp x
  whole : 2*(2*B.J*absoluteMoment) ≤ Real.exp x
  disk : 2*diskCost ≤ Real.exp x
  gap : gapCoeff⁻¹ ≤ Real.exp x
  column : 3*columnCoeff ≤ Real.exp x
  order : 3*orderCoeff ≤ Real.exp x

theorem large_eventually (B : Layout) (μ : Micro) : ∀ᶠ x in atTop, Large B μ x := by
  have h (z : ℝ) : ∀ᶠ x in atTop, z ≤ Real.exp x :=
    Real.tendsto_exp_atTop.eventually (eventually_ge_atTop z)
  filter_upwards [eventually_ge_atTop (1:ℝ),h 16,h (B.price μ),h (pulseCoeff B μ),
    h (2*(2*B.J*absoluteMoment)),h (2*diskCost),h gapCoeff⁻¹,h (3*columnCoeff),
    h (3*orderCoeff)] with x h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  exact ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩

theorem Large.loss (h : Large B μ x₀) (hz : 0 ≤ z)
    (he : z ≤ c * Real.exp (-(2*x₀))) (hc : 3*c ≤ Real.exp x₀) :
    Visible.loss z ≤ Real.exp (-x₀) := by
  have hu : 3*z ≤ Real.exp (-x₀) := by
    calc
      3*z ≤ 3*c*Real.exp (-(2*x₀)) := by rw [mul_assoc]; gcongr
      _ ≤ Real.exp x₀ * Real.exp (-(2*x₀)) :=
        mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; ring_nf
  have ht := Real.exp_le_one_iff.mpr (show -x₀ ≤ 0 by linarith [h.start])
  unfold Visible.loss
  exact (mul_le_mul_of_nonneg_right (show 2+z ≤ 3 by linarith) hz).trans hu

theorem Large.half (h : Large B μ x₀) : Real.exp (-x₀) ≤ 1/2 := by
  rw [Real.exp_neg,inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [h.exp])

end Band
end Barrier.Thermal


