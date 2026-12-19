import Barrier.StripEntire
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

open Complex.HadamardThreeLines Metric
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {φ ψ : ℂ → E} {z : ℂ} {x y : ℝ}


def tax (b r : ℝ) (z : ℂ) := b + 2*z.re*(r+1/4-b) + z.im^2 - z.re^2

def tiltedStrip (φ : ℂ → E) (b r : ℝ) (z : ℂ) :=
  Complex.exp (z^2 - b - 2*z*(r+1/4-b)) • φ z

theorem tilt_norm (φ : ℂ → E) (b r : ℝ) (z : ℂ) :
    ‖tiltedStrip φ b r z‖ = ‖φ z‖ / Real.exp (tax b r z) := by
  rw [tiltedStrip,norm_smul,Complex.norm_exp,div_eq_mul_inv ‖φ z‖,← Real.exp_neg,mul_comm]
  congr 2
  rw [show (1:ℂ)/4 = (((1:ℝ)/4):ℂ) by push_cast; rfl]
  simp [tax,sq,Complex.mul_re,Complex.mul_im]
  ring

theorem tilt_bdd (b r : ℝ) (hb : BddAbove ((norm ∘ φ) '' verticalClosedStrip 0 (1/2))) :
    BddAbove ((norm ∘ tiltedStrip φ b r) '' verticalClosedStrip 0 (1/2)) := by
  obtain ⟨K,hK⟩ := hb
  refine ⟨K / Real.exp (b - |r+1/4-b| - 1/4),?_⟩
  rintro _ ⟨w,hw,rfl⟩
  change w.re ∈ Icc (0:ℝ) (1/2) at hw
  rw [Function.comp_apply,tilt_norm]
  refine div_le_div₀ ((norm_nonneg (φ w)).trans (hK ⟨w,hw,rfl⟩)) (hK ⟨w,hw,rfl⟩)
    (Real.exp_pos _) (Real.exp_le_exp.mpr ?_)
  unfold tax
  nlinarith [hw.1,hw.2,sq_nonneg w.im,abs_nonneg (r+1/4-b),
    neg_abs_le (r+1/4-b)]

theorem damped (hd : Differentiable ℂ φ)
    (hb : BddAbove ((norm ∘ φ) '' verticalClosedStrip 0 (1/2))) (hc : 0 ≤ c)
    (h₀ : ∀ t : ℝ, ‖φ (t*Complex.I)‖ ≤ Real.exp (b+t^2+c*Real.exp |t|))
    (h₁ : ∀ w : ℂ, w.re = 1/2 → ‖φ w‖ ≤ Real.exp r)
    (hz : z.re ∈ Icc (0:ℝ) (1/2)) :
    ‖φ z‖ ≤ Real.exp (tax b r z + 4*c*(Complex.cos z).re) := by
  have ht : Differentiable ℂ (tiltedStrip φ b r) := by unfold tiltedStrip; fun_prop
  have he : ∀ w : ℂ, w.re = 0 ∨ w.re = 1/2 →
      ‖tiltedStrip φ b r w‖ ≤ Real.exp (c * Real.exp |w.im|) := by
    intro w hw
    rw [tilt_norm,div_le_iff₀ (Real.exp_pos _),← Real.exp_add]
    rcases hw with hw|hw
    · have hw' : (w.im:ℂ)*Complex.I = w := by apply Complex.ext <;> simp [hw]
      have h := h₀ w.im
      rw [hw'] at h
      apply h.trans_eq
      unfold tax
      rw [hw]
      congr 1
      ring
    · apply (h₁ w hw).trans
      rw [Real.exp_le_exp,tax,hw]
      nlinarith [sq_nonneg w.im,mul_nonneg hc (Real.exp_pos |w.im|).le]
  have h := strip_cosine ht (tilt_bdd b r hb) hc he hz
  rwa [tilt_norm,div_le_iff₀ (Real.exp_pos _),← Real.exp_add,add_comm] at h


end Barrier.Multi


