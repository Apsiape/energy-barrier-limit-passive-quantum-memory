import Barrier.KickIncrement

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

open Complex.HadamardThreeLines
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

open scoped ComplexConjugate
open TwoD.B
variable {d : Sites S} {P U : Finset S} {s : ℝ}


theorem near_size [Nonempty A] {B K D R X : Op A} (hd : D.IsHermitian)
    (hc : Commute D R) (hx : Commute R X) (hn : ‖X‖ ≤ 1)
    {b : ℝ} (hr : ‖ratioFlow K (D+R) s‖ ≤ b) (ht : ‖ratioFlow (D+R) K s‖ ≤ b)
    {z : ℂ} (hz : z.re = 0) :
    ‖localPath B K D s X z‖ ≤ b^2 := by
  apply (cKick_le (log_herm B) hz _).trans
  rw [near_factor K s hc hx]
  have he := (cKick_le hd (by simp [Complex.mul_re,hz] : (2*z*s).re = 0) X).trans hn
  exact (quad_bound _ _ _ hr he ht).trans_eq (by rw [mul_one,pow_two])

theorem near_lip [Nonempty A] {B K D R X F : Op A} (hd : D.IsHermitian)
    (hc : Commute D R) (hx : Commute R X) (hn : ‖X‖ ≤ 1)
    {b : ℝ} (hr : ‖ratioFlow K (D+R) s‖ ≤ b) (ht : ‖ratioFlow (D+R) K s‖ ≤ b)
    (hf : Commute F K) (hf' : Commute F D) (hf'' : Commute F X)
    {z w : ℂ} (hz : z.re = 0) (hw : w.re = 0) :
    ‖localPath B K D s X z - localPath B K D s X w‖ ≤
      ((4 * |s| * ‖D‖ + 2*‖-CFC.log B - F‖)*b^2) * ‖z-w‖ := by
  let Z := fun t : ℂ => cKick K s (cKick D ((2*t-1)*s) X)
  have hb := (norm_nonneg _).trans hr
  have hz' (t : ℂ) (h : t.re = 0) : (2*t*s).re = 0 := by simp [Complex.mul_re,h]
  have hfZ : Commute (-F) (Z w) := by
    have he {H Y : Op A} (h : Commute F H) (g : Commute F Y) (v : ℂ) :
        Commute F (cKick H v Y) :=
      (((h.symm.smul_left v).exp_left.symm).mul_right g).mul_right (h.symm.smul_left (-v)).exp_left.symm
    exact (he hf (he hf' hf'' _) _).neg_left
  have hw' : ‖Z w‖ ≤ b^2 := by
    unfold Z
    rw [near_factor K s hc hx]
    exact (quad_bound _ _ _ hr ((cKick_le hd (hz' w hw) X).trans hn) ht).trans_eq
      (by rw [mul_one,pow_two])
  have hzw : ‖Z z - Z w‖ ≤ b * (2*‖D‖ * (2*‖z-w‖*|s|)) * b := by
    unfold Z
    rw [near_factor K s hc hx,near_factor K s hc hx,← Matrix.sub_mul,← Matrix.mul_sub]
    apply quad_bound _ _ _ hr _ ht
    apply (cKick_delta hd X (hz' z hz) (hz' w hw)).trans
    rw [← sub_mul,← mul_sub,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,show ‖(2:ℂ)‖ = 2 by norm_num]
    exact mul_le_mul_of_nonneg_right ((bracket_norm _ _).trans
      (mul_le_of_le_one_right (by positivity) hn)) (by positivity)
  apply (cKick_lip (log_herm B) hfZ hz hw (X := Z z)).trans
  have he : ‖QIT.mlog B - -F‖ = ‖-CFC.log B - F‖ := by
    rw [← norm_neg (-CFC.log B - F),neg_sub,sub_neg_eq_add,sub_neg_eq_add,add_comm]
    rfl
  rw [he]
  apply (add_le_add hzw (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw'
    (by positivity)) (norm_nonneg _))).trans_eq
  ring

end Schatten
end Barrier

