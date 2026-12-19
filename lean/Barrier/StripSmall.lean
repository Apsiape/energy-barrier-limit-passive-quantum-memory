import Barrier.StripGrowth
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


structure SmallDisk (p b a r : ℝ) : Prop where
  top : b ≤ p
  pos : 0 < r
  half : r ≤ 1/2
  radius : 2*r*(p+1/4-b) ≤ 1
  tail : 4*((p-b)*Real.exp (-a))*Real.exp 2 ≤ 1

theorem small_right (h : Growth φ p) (hd : SmallDisk p b a r)
    (h₀ : ∀ t : ℝ, |t| ≤ a → ‖φ (t*Complex.I)‖ ≤ Real.exp (b+t^2))
    (hz : ‖z‖ ≤ r) (hx : 0 ≤ z.re) :
    ‖φ z‖ ≤ Real.exp (b+3) := by
  have hy := (Complex.abs_im_le_norm z).trans hz
  have hv := (Complex.re_le_norm z).trans hz
  have hn : z.re ∈ Icc (0:ℝ) (1/2) := ⟨hx,hv.trans hd.half⟩
  apply (quadratic h hd.top h₀ (r := p) (fun w hw => h.size w (by rw [hw]; norm_num)) hn).trans
  have hc : (Complex.cos z).re ≤ Real.exp 2 := by
    rw [(cosine_parts _).1]
    apply (mul_le_of_le_one_left (Real.cosh_pos z.im).le (Real.cos_le_one _)).trans
    rw [Real.cosh_eq]
    rw [abs_le] at hy
    linarith [Real.exp_le_exp.mpr (by linarith [hy.2,hd.half] : z.im ≤ 2),
      Real.exp_le_exp.mpr (by linarith [hy.1,hd.half] : -z.im ≤ 2)]
  rw [Real.exp_le_exp,tax]
  have hb := (mul_le_mul_of_nonneg_left hc
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 4)
      (mul_nonneg (sub_nonneg.mpr hd.top) (Real.exp_pos (-a)).le))).trans hd.tail
  have hh := (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 2))
    (by linarith [hd.top] : 0 ≤ p+1/4-b)).trans hd.radius
  have hi : z.im^2 ≤ 1 := by
    have := pow_le_pow_left₀ (abs_nonneg _) (hy.trans (hd.half.trans (by norm_num : (1:ℝ)/2 ≤ 1))) 2
    simpa using this
  linarith [sq_nonneg z.re]

theorem small (h : Growth φ p) (hd : SmallDisk p b a r)
    (h₀ : ∀ t : ℝ, |t| ≤ a → ‖φ (t*Complex.I)‖ ≤ Real.exp (b+t^2))
    (hz : ‖z‖ ≤ r) : ‖φ z‖ ≤ Real.exp (b+3) := by
  rcases le_total 0 z.re with hx|hx
  · exact small_right h hd h₀ hz hx
  have h₁ (t : ℝ) (ht : |t| ≤ a) :
      ‖φ (-(t*Complex.I))‖ ≤ Real.exp (b+t^2) := by
    simpa using h₀ (-t) (by simpa)
  simpa using small_right h.neg hd h₁ (z := -z) (by simpa) (by simp [hx])

theorem small_deriv (h : Growth φ p) (hd : SmallDisk p b a r)
    (h₀ : ∀ t : ℝ, |t| ≤ a → ‖φ (t*Complex.I)‖ ≤ Real.exp (b+t^2)) :
    ‖deriv φ 0‖ ≤ Real.exp (b+3)/r := by
  apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hd.pos h.entire.diffContOnCl
  intro w hw
  exact small h hd h₀ (by simpa [mem_sphere] using (mem_sphere.mp hw).le)


end Barrier.Multi


