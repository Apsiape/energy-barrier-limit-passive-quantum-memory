import Barrier.FullEdge
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Real Interval
namespace Barrier.Strip

theorem slope_nonpos {f : ℝ → ℝ} {x : ℝ} (h : HasDerivAt f x 0)
    (hm : ∀ᶠ t in 𝓝[>] (0:ℝ), f t ≤ f 0) : x ≤ 0 := by
  apply le_of_tendsto h.tendsto_slope_zero_right
  filter_upwards [self_mem_nhdsWithin,hm] with t ht he
  rw [zero_add,smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (le_of_lt ht)) (sub_nonpos.mpr he)

theorem slope_sign {f : ℂ → ℂ} {x : ℂ} (hf : Differentiable ℂ f)
    (h0 : f 0 = 1) (hd : HasDerivAt f x 0)
    (hb : ∃ b : ℝ, ∀ z ∈ band, ‖f z‖ ≤ b)
    (hl : ∀ z : ℂ, z.re = 0 → (f z).re ≤ 1)
    (hr : ∀ t, 0 ≤ 1 - (f (edgePoint t)).re) :
    x.re ≤ 0 ∧ x.im = 0 := by
  have hs (z : ℂ) (hz : z ∈ band) : (f z).re ≤ 1 := by
    obtain ⟨b,hb⟩ := hb
    let g (z : ℂ) := Complex.exp (f z)
    have hg : Differentiable ℂ g := hf.cexp
    have hc : ‖g z‖ ≤ Real.exp 1 := by
      apply Schatten.strip_max hg.diffContOnCl _ (Real.exp_pos 1) _ hz
      · refine ⟨Real.exp b,?_⟩
        rintro _ ⟨w,hw,rfl⟩
        exact (Complex.norm_exp _).le.trans
          (Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans (hb w hw)))
      · intro w hw
        rw [show g w = Complex.exp (f w) from rfl,Complex.norm_exp,Real.exp_le_exp]
        rcases hw with hw|hw
        · exact hl w hw
        · have ht : w = edgePoint w.im := Complex.ext hw rfl
          exact sub_nonneg.mp (ht.symm ▸ hr w.im)
    exact Real.exp_le_exp.mp ((Complex.norm_exp _).symm.le.trans hc)
  constructor
  · rw [← Complex.ofReal_zero] at hd
    apply slope_nonpos hd.real_of_complex
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with t ht hu
    rw [Complex.ofReal_zero,h0,Complex.one_re]
    exact hs t (by rw [band,mem_ofPred,Complex.ofReal_re]; exact ⟨le_of_lt ht,le_of_lt hu⟩)
  have hi := ((hasDerivAt_id' (0:ℂ)).mul_const Complex.I)
  have hj := HasDerivAt.comp (0:ℂ) (show HasDerivAt f x (0 * Complex.I) by simpa) hi
  rw [← Complex.ofReal_zero] at hj
  have hm : IsLocalMax (fun t : ℝ => (f (↑t * Complex.I)).re) 0 := by
    apply Eventually.of_forall
    intro t
    change (f (↑t * Complex.I)).re ≤ (f (↑(0:ℝ) * Complex.I)).re
    rw [Complex.ofReal_zero,zero_mul,h0,Complex.one_re]
    exact hl _ (by simp)
  simpa using hm.hasDerivAt_eq_zero hj.real_of_complex

end Barrier.Strip

