import Barrier.QuadForm
import Barrier.SquareTrace

/-! Exchange of a line integral with an integral over labels (or rotations) for a.e. quadratic
families, without joint measurability in the label. The line path must be continuous and
bounded and the line weight integrable. This is the exchange used in `one_rotation`, stated
once for reuse in the interpolation step (Lemma 4.4), where the frequency weight need not be
measurable. -/

noncomputable section
open Matrix MeasureTheory Filter TwoD
open scoped Matrix.Norms.L2Operator ComplexOrder
namespace Barrier.Quad
set_option linter.unusedSectionVars false

variable {ι : Type} [Fintype ι] [DecidableEq ι] {α : Type} [MeasurableSpace α] {μ : Measure α}

theorem line_swap {k : Op ι → α → ℝ} (hq : ∀ᵐ a ∂μ, IsQuad (fun X => k X a))
    (hi : PolarIntegrable k μ) {P : ℝ → Op ι} (hP : Continuous P) {b0 : ℝ}
    (hb : ∀ y, ‖P y‖ ≤ b0) {w : ℝ → ℝ} (hw : Integrable w) :
    Integrable (fun y => (∫ a, k (P y) a ∂μ) * w y) ∧
    (∀ᵐ a ∂μ, Integrable (fun y => k (P y) a * w y)) ∧
    Integrable (fun a => ∫ y, k (P y) a * w y) μ ∧
    ∫ y, (∫ a, k (P y) a ∂μ) * w y = ∫ a, (∫ y, k (P y) a * w y) ∂μ := by
  let g := fun (p r : ι × ι) (y : ℝ) => star (P y p.1 p.2) * P y r.1 r.2 * (w y : ℂ)
  have hg : ∀ p r, Integrable (g p r) := by
    intro p r
    have hm : AEStronglyMeasurable (g p r) :=
      (((hP.matrix_elem p.1 p.2).star.mul (hP.matrix_elem r.1 r.2)).aestronglyMeasurable).mul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable hw.aestronglyMeasurable)
    refine ((hw.norm).const_mul (b0 * b0)).mono' hm (Eventually.of_forall fun y => ?_)
    have e1 := (SquareTrace.entry_le (P y) p.1 p.2).trans (hb y)
    have e2 := (SquareTrace.entry_le (P y) r.1 r.2).trans (hb y)
    have hb0 : 0 ≤ b0 := (norm_nonneg _).trans (hb y)
    simp only [g, norm_mul, norm_star, Complex.norm_real]
    have h3 : ‖P y p.1 p.2‖ * ‖P y r.1 r.2‖ ≤ b0 * b0 := mul_le_mul e1 e2 (norm_nonneg _) hb0
    exact mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
  let m := fun (p r : ι × ι) => ∫ y, g p r y
  have hrow : ∀ (c : ι × ι → ι × ι → ℂ) y,
      (sesq c (P y) (P y)).re * w y = (∑ p, ∑ r, c p r * g p r y).re := by
    intro c y
    rw [← Complex.re_mul_ofReal]
    congr 1
    simp only [sesq, Finset.sum_mul, g]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ => by ring
  have hline : ∀ (c : ι × ι → ι × ι → ℂ),
      Integrable (fun y => (∑ p, ∑ r, c p r * g p r y).re) ∧
      ∫ y, (∑ p, ∑ r, c p r * g p r y).re = (∑ p, ∑ r, c p r * m p r).re := by
    intro c
    have hint : Integrable (fun y => ∑ p, ∑ r, c p r * g p r y) :=
      integrable_finsetSum _ fun p _ => integrable_finsetSum _ fun r _ => (hg p r).const_mul _
    refine ⟨hint.re, ?_⟩
    have hre : ∫ y, (∑ p, ∑ r, c p r * g p r y).re = (∫ y, ∑ p, ∑ r, c p r * g p r y).re :=
      integral_re hint
    rw [hre, integral_finsetSum _ fun p _ => integrable_finsetSum _ fun r _ =>
      (hg p r).const_mul _]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [integral_finsetSum _ fun r _ => (hg p r).const_mul _]
    exact Finset.sum_congr rfl fun r _ => integral_const_mul _ _
  let Hc := fun (p r : ι × ι) => ∫ a, polar (fun X => k X a) p r ∂μ
  have hHc : polar (fun X => ∫ a, k X a ∂μ) = Hc := by
    funext p r
    exact (integral_polar hi p r).symm
  -- the averaged form along the line
  have hG : ∀ y, (∫ a, k (P y) a ∂μ) * w y = (∑ p, ∑ r, Hc p r * g p r y).re := by
    intro y
    rw [quad_integral hq hi (P y), hHc, hrow]
  -- the form at a fixed label along the line
  have hpt : ∀ᵐ a ∂μ, ∀ y, k (P y) a * w y =
      (∑ p, ∑ r, polar (fun X => k X a) p r * g p r y).re := by
    filter_upwards [hq] with a ha
    intro y
    rw [quad_polar ha (P y), hrow]
  have hFa : ∀ᵐ a ∂μ, Integrable (fun y => k (P y) a * w y) ∧
      ∫ y, k (P y) a * w y = (∑ p, ∑ r, polar (fun X => k X a) p r * m p r).re := by
    filter_upwards [hpt] with a ha
    have he : (fun y => k (P y) a * w y) =
        fun y => (∑ p, ∑ r, polar (fun X => k X a) p r * g p r y).re := funext ha
    rw [he]
    exact hline _
  have hcI : ∀ p r, Integrable (fun a => polar (fun X => k X a) p r) μ :=
    fun p r => polar_integrable hi p r
  have hFint : Integrable (fun a => (∑ p, ∑ r, polar (fun X => k X a) p r * m p r).re) μ :=
    (integrable_finsetSum _ fun p _ => integrable_finsetSum _ fun r _ =>
      (hcI p r).mul_const _).re
  have hae : (fun a => ∫ y, k (P y) a * w y) =ᵐ[μ]
      fun a => (∑ p, ∑ r, polar (fun X => k X a) p r * m p r).re := by
    filter_upwards [hFa] with a ha
    exact ha.2
  refine ⟨?_, ?_, hFint.congr hae.symm, ?_⟩
  · simp_rw [hG]; exact (hline Hc).1
  · filter_upwards [hFa] with a ha
    exact ha.1
  · rw [integral_congr_ae hae]
    simp_rw [hG]
    rw [(hline Hc).2]
    have hi2 : Integrable (fun a => ∑ p, ∑ r, polar (fun X => k X a) p r * m p r) μ :=
      integrable_finsetSum _ fun p _ => integrable_finsetSum _ fun r _ => (hcI p r).mul_const _
    have hre : ∫ a, (∑ p, ∑ r, polar (fun X => k X a) p r * m p r).re ∂μ =
        (∫ a, ∑ p, ∑ r, polar (fun X => k X a) p r * m p r ∂μ).re := integral_re hi2
    rw [hre, integral_finsetSum _ fun p _ => integrable_finsetSum _ fun r _ =>
      (hcI p r).mul_const _]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [integral_finsetSum _ fun r _ => (hcI p r).mul_const _]
    exact Finset.sum_congr rfl fun r _ => (integral_mul_const _ _).symm

end Barrier.Quad
