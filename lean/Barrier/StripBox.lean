import Barrier.StripHorizontal

noncomputable section
open Set Filter Topology MeasureTheory
open scoped Real Interval
namespace Barrier.Strip

variable {g : ℂ → ℂ}

theorem line_cont (hg : DifferentiableOn ℂ g band) {a : ℝ} (ha : a ∈ Icc (0:ℝ) (1/2)) :
    Continuous (fun t => g (line a t)) :=
  hg.continuousOn.comp_continuous (by unfold line; fun_prop) (fun t => line_mem ha t)

theorem box (hg : DifferentiableOn ℂ g band) {T M : ℝ} (ht : 1 ≤ T)
    (hs : ∀ a t : ℝ, a ∈ Icc (0:ℝ) (1/2) → |t| = T → ‖g (line a t)‖ ≤ M)
    (hl : ∀ t : ℝ, t ≠ 0 → (g (line 0 t)).re ≤ 0)
    (hr : ∀ t : ℝ, 0 ≤ (g (line (1/2) t)).re) :
    (∫ t in (-1:ℝ)..1, (g (line (1/2) t)).re) ≤ M := by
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
  apply le_trans (intervalIntegral.integral_mono_interval (neg_le_neg ht) (by norm_num) ht
    (Eventually.of_forall hr) ((Complex.continuous_re.comp hc').intervalIntegrable _ _))
  rw [he _ hc] at hneg
  rw [he _ hc']
  have h₁ := (abs_le.mp (hh T (abs_of_nonneg hT))).2
  have h₂ := (abs_le.mp (hh (-T) (by simp [abs_of_nonneg hT]))).1
  unfold line at h₁ h₂ hneg ⊢
  linarith

end Barrier.Strip

