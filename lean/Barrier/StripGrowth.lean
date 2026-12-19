import Barrier.StripDamp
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


structure Growth (φ : ℂ → E) (p : ℝ) : Prop where
  entire : Differentiable ℂ φ
  size : ∀ z : ℂ, |z.re| ≤ 1/2 → ‖φ z‖ ≤ Real.exp p

theorem Growth.neg (h : Growth φ p) : Growth (fun z => φ (-z)) p where
  entire := h.entire.comp differentiable_id.neg
  size := fun z hz => h.size (-z) (by simpa using hz)

theorem Growth.sub (h : Growth φ p) (g : Growth ψ p) :
    Growth (fun z => φ z - ψ z) (p+1) where
  entire := h.entire.sub g.entire
  size := by
    intro z hz
    apply (norm_sub_le _ _).trans
    rw [Real.exp_add]
    have he := Real.add_one_le_exp 1
    nlinarith [h.size z hz,g.size z hz,Real.exp_pos p]

theorem quadratic (h : Growth φ p) (hp : b ≤ p)
    (h₀ : ∀ t : ℝ, |t| ≤ a → ‖φ (t*Complex.I)‖ ≤ Real.exp (b+t^2))
    (h₁ : ∀ w : ℂ, w.re = 1/2 → ‖φ w‖ ≤ Real.exp r)
    (hz : z.re ∈ Icc (0:ℝ) (1/2)) :
    ‖φ z‖ ≤ Real.exp (tax b r z + 4*((p-b)*Real.exp (-a))*(Complex.cos z).re) := by
  have hb : BddAbove ((norm ∘ φ) '' verticalClosedStrip 0 (1/2)) := by
    refine ⟨Real.exp p,?_⟩
    rintro _ ⟨w,hw,rfl⟩
    change w.re ∈ Icc (0:ℝ) (1/2) at hw
    exact h.size w (by rw [abs_of_nonneg hw.1]; exact hw.2)
  have hc := mul_nonneg (sub_nonneg.mpr hp) (Real.exp_pos (-a)).le
  apply damped h.entire hb hc _ h₁ hz
  intro t
  rcases le_total |t| a with ht|ht
  · exact (h₀ t ht).trans (Real.exp_le_exp.mpr (le_add_of_nonneg_right
      (mul_nonneg hc (Real.exp_pos _).le)))
  apply (h.size _ (by simp)).trans
  rw [Real.exp_le_exp,mul_assoc,← Real.exp_add]
  linarith [sq_nonneg t,mul_le_mul_of_nonneg_left
    (Real.one_le_exp_iff.mpr (by linarith : 0 ≤ -a+|t|)) (sub_nonneg.mpr hp)]


end Barrier.Multi


