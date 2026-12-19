import Barrier.RatioEvolution

noncomputable section
open Matrix TwoD Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]


open SquareTrace
namespace Schatten
variable {p q : ℝ} {X Y : Op A}

open TwoD.B
variable {d : Sites S} {P : Finset S}
variable {b : Bounds} {β : ℝ} {h : Interaction d} {s : ℝ}

open NormedSpace
variable {F : Super (Config d)} {a : ℝ}
variable {U : Finset S} {j : ℕ}


theorem gen_total (hh : Bounded b β h) (l : Layers h P U j)
    (ht : |s| * adCost b * 8 ≤ 1/2) :
    ‖relativeGen (β • energy h) (cutK h β P) (cutK (internal h U) β P) s
      (β • energy h - cutK h β P)‖ ≤ 16 * (1/2:ℝ)^j * boundary h β P := by
  let D := cutK h β P
  let E := cutK (internal h U) β P
  let K := β • energy h
  have he : relativeGen K D E s (β • energy h - cutK h β P) =
      ∑ i, relativeGen K D E s (cutTerm h β P i) := by
    rw [show β • energy h - cutK h β P = ∑ i, cutTerm h β P i from cut_eq _ _ _]
    simp only [relativeGen,kick,Matrix.mul_sum,Matrix.sum_mul,← Finset.sum_sub_distrib]
  rw [he,boundary,Finset.mul_sum]
  apply (norm_sum_le _ _).trans
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : h.supp i ⊆ P
  · simp [cutTerm,hi,relativeGen,kick]
  by_cases hd : Disjoint (h.supp i) P
  · simp [cutTerm,hd,relativeGen,kick]
  exact gen_local hh l ht (hh.2 i).1 (l.start i hi hd) (cut_local h β P i)

theorem ratio_estimate (hh : Bounded b β h) (l : Layers h P U j)
    (hs : 0 ≤ s) (ht : s * adCost b * 8 ≤ 1/2) :
    ‖truncateRatio h β P U s - 1‖ ≤
      Real.exp (16 * (1/2:ℝ)^j * boundary h β P * s) - 1 := by
  have := config_ne d
  have hb := boundary_nonneg h β P
  apply ratio_ode _ _ _ _ (cut_same l β) hs (by positivity)
  intro t ht'
  apply gen_total hh l
  rw [abs_of_nonneg ht'.1]
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ht'.2 (adCost_pos _).le) (by norm_num)).trans ht

theorem exp_small {x : ℝ} (hx : 0 ≤ x) (hs : x ≤ 1/2) :
    Real.exp x - 1 ≤ 2 * x := by
  have he := Real.add_one_le_exp (-x)
  rw [Real.exp_neg,← one_div,le_div_iff₀ (Real.exp_pos _)] at he
  apply le_of_mul_le_mul_left _ (by linarith : 0 < 1-x)
  nlinarith

theorem trim_error (hp : 1 ≤ p) {d x y : ℝ} (hd : 0 ≤ d) (hx : 0 ≤ x)
    (hy : y ≤ 2) (he : y ≤ p * (2 * (2*d + (Real.exp (x*(1/p)) - 1)))) :
    y ≤ 4*p*d + 4*x := by
  have hp' : 0 < p := zero_lt_one.trans_le hp
  rcases le_total (x*(1/p)) (1/2) with h|h
  · have ht := exp_small (by positivity) h
    apply he.trans
    calc
      _ ≤ p * (2 * (2*d + 2*(x*(1/p)))) := by gcongr
      _ = _ := by field_simp; ring
  rw [← mul_div_assoc,mul_one,le_div_iff₀ hp'] at h
  nlinarith [mul_nonneg hp'.le hd]

end Schatten
end Barrier

