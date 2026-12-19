import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! A direct route to the common parameter in §4. A quadratic test isolates
the segment of the far edge we need. This gives a minimum estimate without
requiring an integral version of interpolation. -/
noncomputable section
open Complex.HadamardThreeLines Set Filter Topology

namespace Barrier

def edgePoint (t : ℝ) : ℂ := ⟨1/2,t⟩

/-- A nonnegative real part on both boundaries, vanishing at the origin,
controls the minimum on the specified far-edge segment by its normal derivative. -/
theorem edge_minimum (f : ℂ → ℂ) (hd : Differentiable ℂ f)
    {x B : ℝ} (h0 : (f 0).re = 0)
    (hx : HasDerivAt (fun t : ℝ => (f t).re) x 0)
    (hB : ∀ z : ℂ, z.re ∈ Icc (0:ℝ) (1/2) → -B ≤ (f z).re)
    (hL : ∀ z : ℂ, z.re = 0 → 0 ≤ (f z).re)
    (hR : ∀ z : ℂ, z.re = 1/2 → 0 ≤ (f z).re) :
    ∃ t ∈ Icc (-1:ℝ) 1, (f (edgePoint t)).re ≤ x := by
  have hc : Continuous edgePoint := by
    have he : edgePoint = fun t : ℝ => (1/2 : ℂ) + t * Complex.I := by
      funext t
      apply Complex.ext <;> simp [edgePoint]
    rw [he]
    fun_prop
  have hc' : Continuous (fun t => (f (edgePoint t)).re) :=
    Complex.continuous_re.comp (hd.continuous.comp hc)
  obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMinOn
    (show (Icc (-1:ℝ) 1).Nonempty from ⟨0,by norm_num⟩) hc'.continuousOn
  let m := (f (edgePoint t)).re
  have hn : 0 ≤ m := hR _ rfl
  let F (z : ℂ) := Complex.exp (m * (z + z*z) - f z)
  have hf : Differentiable ℂ F := by unfold F; fun_prop
  have hnF (z : ℂ) : ‖F z‖ =
      Real.exp (m * (z.re + z.re*z.re - z.im*z.im) - (f z).re) := by
    unfold F
    rw [Complex.norm_exp,Complex.sub_re,Complex.re_ofReal_mul,Complex.add_re,
      Complex.mul_re,← add_sub_assoc]
  have hb : BddAbove ((norm ∘ F) '' verticalClosedStrip 0 (1/2)) := by
    refine ⟨Real.exp (m+B),?_⟩
    rintro _ ⟨z,hz,rfl⟩
    change z.re ∈ Icc (0:ℝ) (1/2) at hz
    rw [Function.comp_apply,hnF,Real.exp_le_exp]
    have hh : z.re + z.re*z.re - z.im*z.im ≤ 1 := by
      nlinarith [hz.1,hz.2,sq_nonneg z.im]
    linarith [mul_le_mul_of_nonneg_left hh hn,hB z hz]
  have hl : ∀ z ∈ Complex.re ⁻¹' {(0:ℝ)}, ‖F z‖ ≤ 1 := by
    intro z hz
    change z.re = 0 at hz
    rw [hnF,Real.exp_le_one_iff,hz]
    nlinarith [hL z hz, mul_nonneg hn (sq_nonneg z.im)]
  have hr : ∀ z ∈ Complex.re ⁻¹' {(1/2:ℝ)}, ‖F z‖ ≤ 1 := by
    intro z hz
    change z.re = 1/2 at hz
    rw [hnF,Real.exp_le_one_iff,hz]
    by_cases hu : z.im ∈ Icc (-1:ℝ) 1
    · have he : edgePoint z.im = z := by apply Complex.ext; exact hz.symm; rfl
      have hu' : m ≤ (f z).re := by
        have hh : m ≤ (f (edgePoint z.im)).re := hm hu
        rwa [he] at hh
      nlinarith [mul_nonneg hn (sq_nonneg z.im)]
    · have hh : 1 ≤ z.im*z.im := by
        simp only [mem_Icc,not_and_or,not_le] at hu
        rcases hu with h|h <;> nlinarith
      nlinarith [hR z hz,mul_le_mul_of_nonneg_left hh hn]
  refine ⟨t,ht,?_⟩
  apply ge_of_tendsto hx.tendsto_slope_zero_right
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with y hy hy'
  have h₁ : 0 < y := hy
  have h₂ : y < 1/2 := hy'
  have hd' : (y : ℂ) ∈ verticalClosedStrip 0 (1/2) := ⟨h₁.le,h₂.le⟩
  have hu := norm_le_interp_of_mem_verticalClosedStrip' (by norm_num : (0:ℝ) < 1/2)
    hd' hf.diffContOnCl hb hl hr
  rw [Real.one_rpow, Real.one_rpow,one_mul,hnF,Real.exp_le_one_iff,
    Complex.ofReal_re,Complex.ofReal_im] at hu
  simp only [zero_add,Complex.ofReal_zero,h0,sub_zero,smul_eq_mul]
  change m ≤ _
  rw [le_inv_mul_iff₀ h₁]
  nlinarith [mul_nonneg hn (sq_nonneg y)]

/-- Apply the comparison to the sum of the two errors. The inputs are
the scalar ordered traces, with squared errors u and v on the far edge. -/
theorem common_parameter (f g : ℂ → ℂ) (u v : ℝ → ℝ)
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    {x B : ℝ} (hf0 : f 0 = 1) (hg0 : g 0 = 1)
    (hf' : HasDerivAt (fun t : ℝ => (f t).re) (-x) 0)
    (hg' : HasDerivAt (fun t : ℝ => (g t).re) (-x) 0)
    (hb : ∀ z : ℂ, z.re ∈ Icc (0:ℝ) (1/2) → (f z).re + (g z).re ≤ B)
    (hl : ∀ z : ℂ, z.re = 0 → (f z).re ≤ 1 ∧ (g z).re ≤ 1)
    (hr : ∀ t, 0 ≤ u t ∧ 0 ≤ v t ∧ u t = 2*(1-(f (edgePoint t)).re) ∧
      v t = 2*(1-(g (edgePoint t)).re)) :
    ∃ t ∈ Icc (-1:ℝ) 1, u t ≤ 4*x ∧ v t ≤ 4*x := by
  let G := fun z => (1 - f z) + (1 - g z)
  have he (z) : (G z).re = (1 - (f z).re) + (1 - (g z).re) := by simp [G]
  have hd : Differentiable ℂ G := by unfold G; fun_prop
  have hD : HasDerivAt (fun y : ℝ => (G y).re) (0 - -x+(0 - -x)) 0 := by
    simp only [he]
    exact ((hasDerivAt_const (0:ℝ) (1:ℝ)).sub hf').add
      ((hasDerivAt_const (0:ℝ) (1:ℝ)).sub hg')
  have h₁ (z : ℂ) (hz : z.re ∈ Icc (0:ℝ) (1/2)) : -B ≤ (G z).re := by
    rw [he]
    linarith [hb z hz]
  have h₂ (z : ℂ) (hz : z.re = 0) : 0 ≤ (G z).re := by
    rw [he]
    exact add_nonneg (sub_nonneg.mpr (hl z hz).1) (sub_nonneg.mpr (hl z hz).2)
  have h₃ (z : ℂ) (hz : z.re = 1/2) : 0 ≤ (G z).re := by
    have ht : edgePoint z.im = z := by apply Complex.ext; exact hz.symm; rfl
    obtain ⟨hp,hq,hu,hv⟩ := hr z.im
    rw [ht] at hu hv
    rw [he]
    linarith
  obtain ⟨t,ht,hs⟩ := edge_minimum G hd (by simp [G,hf0,hg0]) hD h₁ h₂ h₃
  obtain ⟨hp,hq,hu,hv⟩ := hr t
  rw [he] at hs
  exact ⟨t,ht,by linarith,by linarith⟩

end Barrier
