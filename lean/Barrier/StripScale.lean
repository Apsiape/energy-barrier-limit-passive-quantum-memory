import Barrier.StripOrigin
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


structure Scale (p a x r b : ℝ) : Prop where
  width : 0 ≤ a
  point : 0 < x
  inside : x < r
  region : SmallDisk p x a r
  difference : SmallDisk (p+1) b a r
  slope : Real.exp (b+3)/r ≤ 1
  tail : 4*((p-x)*Real.exp (-a)) ≤ x
  remainder : x*(4*Real.exp (x+3)/r^2) ≤ 1

variable {F G : ℂ → ℂ}

theorem lower_estimate (h : Growth F p) (g : Growth G p) (hs : Scale p a x r b)
    (hm : |-(x*(q+5))| ≤ 1) (hq : x*(q+5)^2 ≤ 1)
    (ho : G 0 = 1) (hd : -q-1 ≤ (deriv G 0).re)
    (h₀ : ∀ t : ℝ, |t| ≤ a → ‖F (t*Complex.I)‖ ≤ Real.exp (x+t^2))
    (he : ∀ t : ℝ, |t| ≤ a → ‖F (t*Complex.I)-G (t*Complex.I)‖ ≤ Real.exp (b+t^2))
    (hx : ‖F 0 - G 0‖ ≤ x) :
    Real.exp (-(x*(q+5))) ≤ ‖F x‖ := by
  rw [ho] at hx
  apply lower_point hs.point hm hq hx
  · have hg := (small_deriv (h.sub g) hs.difference he).trans hs.slope
    change ‖deriv (F-G) 0‖ ≤ 1 at hg
    rw [deriv_sub (h.entire 0) (g.entire 0)] at hg
    have hh := (abs_le.mp ((Complex.abs_re_le_norm _).trans hg)).1
    rw [Complex.sub_re] at hh
    linarith
  · have ht := taylor h.entire hs.region.pos
      (fun z hz => small h hs.region h₀ (show ‖z‖ ≤ r by simpa using (mem_ball.mp hz).le))
      (z := (x:ℂ)) (by rw [Complex.norm_real,Real.norm_of_nonneg hs.point.le]; exact hs.inside)
    rw [Complex.norm_real,Real.norm_of_nonneg hs.point.le,sq,mul_assoc] at ht
    exact ht.trans (mul_le_of_le_one_right hs.point.le hs.remainder)

theorem near_sum (h₀ : ‖z‖ ≤ Real.exp (t^2)*c) {w : ℂ}
    (he : ‖w-z‖ ≤ y) (hy : 0 ≤ y) (hc : c+y ≤ 1+x) :
    ‖w‖ ≤ Real.exp (x+t^2) := by
  have hx := hc.trans (by linarith [Real.add_one_le_exp x] : 1+x ≤ Real.exp x)
  have ht := Real.one_le_exp_iff.mpr (sq_nonneg t)
  rw [Real.exp_add]
  nlinarith only [norm_sub_norm_le w z,h₀,he,mul_le_mul_of_nonneg_right ht hy,
    mul_le_mul_of_nonneg_left hx (Real.exp_pos (t^2)).le]


end Barrier.Multi


