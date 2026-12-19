import Barrier.BlockSeries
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

/-- Complex conjugations with total absolute time r. Reversing the list
and negating the times gives the inverse with the same budget. -/
inductive Turns (a : Bounds) : (Alg d →L[ℂ] Alg d) → ℝ → Prop
  | nil : Turns a (ContinuousLinearMap.id ℂ _) 0
  | next {h : Interaction d} {β : ℝ} {z : ℂ} {f : Alg d →L[ℂ] Alg d} {r : ℝ}
      (prev : Turns a f r) (hh : ActiveBound a β h) :
      Turns a (f.comp (turn (β • energy h) z)) (r+‖z‖)

variable {f : Alg d →L[ℂ] Alg d}

theorem Turns.nonneg (g : Turns a f r) : 0 ≤ r := by
  induction g with
  | nil => exact le_rfl
  | next _ _ ih => exact add_nonneg ih (norm_nonneg _)

theorem Turns.growth (g : Turns a f r) (hr : r*speed a < 1)
    (hc : 0 ≤ c) (hφ : TestsProduct φ c) :
    Growth a (φ.comp f) (1/(1-r*speed a)) c := by
  have hp := speed_pos a
  induction g with
  | nil =>
    simpa using initial a hc hφ
  | @next h β z f r _ hh ih =>
    have h₁ : r*speed a < 1 := by linarith [mul_nonneg (norm_nonneg z) hp.le]
    have h₂ : 0 < 1-r*speed a := by linarith
    have h₃ : ‖z‖*speed a*(1/(1-r*speed a)) < 1 := by
      rw [← mul_div_assoc,div_lt_iff₀ h₂];linarith
    have h₄ : 1/(1-r*speed a)/(1-‖z‖*speed a*(1/(1-r*speed a))) =
        1/(1-(r+‖z‖)*speed a) := by
      have h₅ : 0 < 1-‖z‖*speed a*(1/(1-r*speed a)) := by linarith
      have h₆ : 0 < 1-(r+‖z‖)*speed a := by linarith
      rw [div_eq_div_iff h₅.ne' h₆.ne']
      field_simp
      ring
    rw [← h₄]
    exact (ih h₁).next (by positivity) hc hh h₃

theorem Turns.bound (g : Turns a f r) (hr : r*speed a ≤ 1/2)
    (hs : P.card ≤ (k+1)*a.m₀) (hx : Localizes P T)
    (hu : 0 ≤ u) (ht : ProductBound T u) :
    ProductBound (f T) ((1+2*r*speed a)^(k+1)*u) := by
  have hr' : r*speed a < 1 := by linarith
  have hv : 0 < 1-r*speed a := by linarith
  have h₁ : 1/(1-r*speed a) ≤ 1+2*r*speed a := by
    rw [div_le_iff₀ hv]
    have h₂ := mul_nonneg g.nonneg (speed_pos a).le
    linarith [mul_le_mul_of_nonneg_left hr h₂]
  intro φ c hc hφ
  apply (g.growth hr' hc hφ k P hs T hx u hu ht).trans
  gcongr

end Barrier.Block


