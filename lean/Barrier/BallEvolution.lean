import Barrier.ComplexTail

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

variable {h : Interaction d} {b : Bounds} {β : ℝ} {j : ℕ}

theorem evolve_scale (hh : Bounded b β h) (hs : |s| * adCost b * 2 ≤ 1/2) :
    ScaleBound b 2 (evolve (β • energy h) s) := by
  have hs0 : ScaleBound b 1 (ContinuousLinearMap.id ℝ (Alg d)) := by intro k u _ V _; simp
  simpa using post_bound hh zero_lt_one hs0 (s := s) (by simpa using hs)

theorem near_ball (hh : Bounded b β h) (hs : |s| * adCost b * 2 ≤ 1/2)
    {D : Interaction d} (hd : Bounded b β D) {X : Alg d} {u : Finset S}
    (hu : u.card ≤ b.m₀) (hx : Localizes u X)
    (he : ∀ n < j, (ad (β • energy h) ^ n) X = (ad (β • energy D) ^ n) X)
    (B : Alg d) {z : ℂ} (hz : z.re = 0) (ht : ‖(2*z-1)*s‖ * adCost b * 4 ≤ 1/2) :
    ‖localPath B (β • energy h) (β • energy D) s X z -
      cKick (QIT.mlog B) z (cKick (β • energy h) (2*z*s) X)‖ ≤
      8 * (1/2:ℝ)^j * ‖X‖ := by
  have := config_ne d
  let K := β • energy h
  let L := β • energy D
  let t := (2*z-1)*s
  have hc (c : ℂ) (Y : Alg d) : evolve K s (c • Y) = c • evolve K s Y := by
    rw [evolve_eq,evolve_eq,kick,kick,Matrix.mul_smul,Matrix.smul_mul]
  have hb := complex_compare hh hd (by norm_num) (evolve_scale hh hs) hc
    (z := t) (by norm_num; exact ht) hu hx he
  have hf (Y : Alg d) : evolve K s Y = cKick K s Y := by rw [cKick_real,evolve_eq]
  have hr : cKick K s (cKick K t X) = cKick K (2*z*s) X := by
    rw [cKick_pair,show (s:ℂ)+t = 2*z*s by unfold t; ring]
  rw [map_sub,hf,hf,hr,norm_sub_rev] at hb
  have ho (X Y : Alg d) : cKick (QIT.mlog B) z X - cKick (QIT.mlog B) z Y =
      cKick (QIT.mlog B) z (X-Y) := by rw [cKick,cKick,cKick,Matrix.mul_sub,Matrix.sub_mul]
  rw [localPath,ho]
  apply (cKick_le (log_herm B) hz _).trans
  exact hb.trans_eq (by ring)

theorem time_radius {z : ℂ} (hz : z.re = 0) {w : ℝ} (hw : |z.im| ≤ w)
    (ht : (2*w+1) * |s| * adCost b * 4 ≤ 1/2) :
    ‖(2*z-1)*s‖ * adCost b * 4 ≤ 1/2 := by
  have hm : ‖z‖ ≤ w := by
    rw [← Complex.re_add_im z,hz,Complex.ofReal_zero,zero_add,norm_mul,Complex.norm_I,
      mul_one,Complex.norm_real,Real.norm_eq_abs]
    exact hw
  have he : ‖2*z-1‖ ≤ 2*w+1 := by
    apply (norm_sub_le _ _).trans
    rw [norm_mul,show ‖(2:ℂ)‖ = 2 by norm_num,norm_one]
    linarith
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  have := adCost_pos b
  apply le_trans _ ht
  gcongr

end Schatten
end Barrier

