import Barrier.PickGenerator
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Real Interval
namespace Barrier.Strip

theorem horizontal_large {f : ℂ → ℂ} {x b : ℝ} (h0 : f 0 = 1) (hd : HasDerivAt f (-(x:ℂ)) 0)
    (hb : ∀ z ∈ band, ‖f z‖ ≤ b) (hx : 0 ≤ x) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ a t : ℝ, a ∈ Icc (0:ℝ) (1/2) → |t| = T →
      ‖regular f x (line a t)‖ ≤ ε + 2 * (x/π) := by
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop ((1+b)/ε)] with T ht ht'
  intro a t ha he
  let z := line a t
  have hz : z ∈ band := line_mem ha t
  have hn : z ≠ 0 := fun h => by
    have : |z.im| = T := by rw [line_im,he]
    rw [h,Complex.zero_im,abs_zero] at this
    linarith
  have hp : T ≤ ‖s z‖ := by
    have h := sin_lower (π*z)
    rw [Complex.im_ofReal_mul,abs_mul,abs_of_pos Real.pi_pos,line_im,he] at h
    change T ≤ ‖Complex.sin (π*z)‖
    nlinarith [Real.pi_gt_three]
  have hp' := ht.trans hp
  have hl : (1+b)/ε ≤ ‖s z‖ ^ 2 :=
    (ht'.trans hp).trans (by nlinarith)
  have hm : ‖(1 - f z)/s z^2‖ ≤ ε := by
    rw [norm_div,norm_pow,div_le_iff₀ (by nlinarith : 0 < ‖s z‖ ^ 2)]
    apply (norm_sub_le _ _).trans
    rw [norm_one]
    linarith [hb z hz,(div_le_iff₀ hε).mp hl]
  rw [regular_eq h0 hd hz hn]
  apply (norm_sub_le _ _).trans
  apply add_le_add hm
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ x/π),
    mul_comm 2]
  exact mul_le_mul_of_nonneg_left (cot_bound z hp') (by positivity)

theorem whole_box {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g band) {T M : ℝ} (ht : 1 ≤ T)
    (hs : ∀ a t : ℝ, a ∈ Icc (0:ℝ) (1/2) → |t| = T → ‖g (line a t)‖ ≤ M)
    (hl : ∀ t : ℝ, t ≠ 0 → (g (line 0 t)).re ≤ 0) :
    (∫ t in -T..T, (g (line (1/2) t)).re) ≤ M := by
  have hT : 0 ≤ T := by linarith
  have hd := Complex.integral_boundary_rect_eq_zero_of_differentiableOn g
    (line 0 (-T)) (line (1/2) T) (by
      rw [line_re,line_re,uIcc_of_le (by norm_num : (0:ℝ) ≤ 1/2)]
      exact hg.mono fun z hz => hz.1)
  simp only [line_re,line_im,smul_eq_mul] at hd
  have hi := congrArg Complex.im hd
  simp only [Complex.sub_im,Complex.add_im,Complex.I_mul_im,Complex.zero_im] at hi
  have hh (t : ℝ) (he : |t| = T) : |(∫ a in (0:ℝ)..1/2, g (line a t)).im| ≤ M * (1/2) := by
    apply (Complex.abs_im_le_norm _).trans
    have hu := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0:ℝ)) (b := 1/2) (C := M) (f := fun a => g (line a t)) (by
        intro a ha
        rw [uIoc_of_le (by norm_num : (0:ℝ) ≤ 1/2)] at ha
        exact hs a t (Ioc_subset_Icc_self ha) he)
    simpa using hu
  have hc := line_cont hg (show (0:ℝ) ∈ Icc 0 (1/2) by norm_num)
  have hc' := line_cont hg (show (1/2:ℝ) ∈ Icc 0 (1/2) by norm_num)
  have he (a : ℝ) (h : Continuous (fun t => g (line a t))) :
      (∫ t in -T..T, (g (line a t)).re) = (∫ t in -T..T, g (line a t)).re :=
    Complex.reCLM.intervalIntegral_comp_comm (h.intervalIntegrable _ _)
  have hneg : (∫ t in -T..T, (g (line 0 t)).re) ≤ 0 := by
    have hp := intervalIntegral.integral_mono_ae (neg_le_self hT)
      ((Complex.continuous_re.comp hc).intervalIntegrable (-T) T (μ := volume))
      (intervalIntegrable_const (c := (0:ℝ))) (by
        filter_upwards [show ∀ᵐ t : ℝ, t ≠ 0 by simp [ae_iff] ] with t ht'
        exact hl t ht')
    simpa using hp
  rw [he _ hc] at hneg
  rw [he _ hc']
  have h₁ := (abs_le.mp (hh T (abs_of_nonneg hT))).2
  have h₂ := (abs_le.mp (hh (-T) (by simp [abs_of_nonneg hT]))).1
  unfold line at h₁ h₂ hneg ⊢
  linarith

end Barrier.Strip

