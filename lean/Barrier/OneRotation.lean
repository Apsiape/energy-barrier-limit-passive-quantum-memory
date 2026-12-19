import Barrier.QuadDissipation
import Barrier.SquareTrace
import Barrier.MeanOrders
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Lemma 4.3 of the cited production estimate (one rotation on the middle line): for a faithful
joint state at a regular instant, one element of the closed rotation group gives a middle-line
integral of the joint dissipation form, with weight 1/cosh(πy)², at most production / c_d.
The rotation and line integrals are exchanged through the quadratic structure of the form. -/

noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder ComplexConjugate
open TwoD TwoD.B
namespace Barrier.Production
open Quad
set_option linter.unusedSectionVars false

theorem sq_le_sinh_sq (x : ℝ) : x ^ 2 ≤ Real.sinh x ^ 2 := by
  rcases le_total 0 x with h | h
  · exact pow_le_pow_left₀ h (Real.self_le_sinh_iff.mpr h) 2
  · have h1 : -x ≤ Real.sinh (-x) := Real.self_le_sinh_iff.mpr (by linarith)
    rw [Real.sinh_neg] at h1
    nlinarith

theorem line_weight_le (y : ℝ) : 1 / Real.cosh (Real.pi * y) ^ 2 ≤ (1 + y ^ 2)⁻¹ := by
  have h1 : (Real.pi * y) ^ 2 ≤ Real.sinh (Real.pi * y) ^ 2 := sq_le_sinh_sq _
  have h2 : y ^ 2 ≤ (Real.pi * y) ^ 2 := by
    rw [mul_pow]
    have : (1:ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    nlinarith [sq_nonneg y]
  have h3 : 1 + y ^ 2 ≤ Real.cosh (Real.pi * y) ^ 2 := by rw [Real.cosh_sq]; linarith
  rw [one_div]
  exact inv_anti₀ (by positivity) h3

theorem line_weight_cont : Continuous (fun y : ℝ => 1 / Real.cosh (Real.pi * y) ^ 2) :=
  continuous_const.div (by fun_prop) fun y => (pow_pos (Real.cosh_pos _) 2).ne'

theorem line_weight_int : Integrable (fun y : ℝ => 1 / Real.cosh (Real.pi * y) ^ 2) := by
  refine integrable_inv_one_add_sq.mono' line_weight_cont.aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact line_weight_le y

variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
variable {A : Type} [Fintype A] [DecidableEq A]

/-- One rotation in the closed group for the integrated middle-line form. -/
theorem one_rotation {b : Bath} {β : ℝ} {H₀ : Alg d} {F : Tests d} {M : SuperC (Config d)}
    {ρ : Op (A × Config d)} (hk : (β • H₀).IsHermitian) (h : regular b β H₀ F M)
    (hf : FormFinite b.filter β H₀ F) (hρ : State ρ) (hp : ρ.PosDef) :
    ∃ V : Rotations (β • H₀),
      Integrable (fun y => form b.filter β H₀ F
        (pulse (withSystem A (β • H₀)) (extend (rotMap V) ρ) (edgePoint y)) /
          Real.cosh (Real.pi * y) ^ 2) ∧
      b.cd * (∫ y, form b.filter β H₀ F
        (pulse (withSystem A (β • H₀)) (extend (rotMap V) ρ) (edgePoint y)) /
          Real.cosh (Real.pi * y) ^ 2) ≤ production (β • H₀) M ρ := by
  let := config_ne d
  have : Nonempty (A × Config d) := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    have ht := hρ.2
    simp [Matrix.trace] at ht
  have hJ : (withSystem A (β • H₀)).IsHermitian := herm_system A hk
  obtain ⟨μ, hμ, hu⟩ := joint_floor A hk h.2.2
  obtain ⟨_, hci, hcb⟩ := cost_budget hk h hρ hp
  let P : ℝ → Op (A × Config d) := fun y => pulse (withSystem A (β • H₀)) ρ (edgePoint y)
  let w : ℝ → ℝ := fun y => 1 / Real.cosh (Real.pi * y) ^ 2
  let q : Rotations (β • H₀) → Op (A × Config d) → ℝ :=
    fun V X => form b.filter β H₀ F (extend (rotMap V) X)
  have hq : ∀ V, IsQuad (q V) := fun V => rotated_form_quad hf (rotMap V)
  have hpi : PolarIntegrable (fun X V => q V X) μ := fun _ _ =>
    ⟨(hu _).1, (hu _).1, (hu _).1, (hu _).1⟩
  let hc := fun (p r : (A × Config d) × (A × Config d)) (V : Rotations (β • H₀)) =>
    polar (q V) p r
  have hcI : ∀ p r, Integrable (hc p r) μ := fun p r => polar_integrable hpi p r
  let Hc := fun (p r : (A × Config d) × (A × Config d)) => ∫ V, hc p r V ∂μ
  -- the pulse is continuous and bounded on the line
  obtain ⟨b0, hb0⟩ := (strip_pulse hJ ρ).bound
  have hPc : Continuous P := (strip_pulse hJ ρ).holo.continuous.comp edgePoint_cont
  have hPb : ∀ y, ‖P y‖ ≤ b0 := fun y => hb0 _ (by simp [edgePoint])
  let g := fun (p r : (A × Config d) × (A × Config d)) (y : ℝ) =>
    star (P y p.1 p.2) * P y r.1 r.2 * (w y : ℂ)
  have hg : ∀ p r, Integrable (g p r) := by
    intro p r
    have hm : Continuous (g p r) :=
      ((hPc.matrix_elem p.1 p.2).star.mul (hPc.matrix_elem r.1 r.2)).mul
        (Complex.continuous_ofReal.comp line_weight_cont)
    refine (line_weight_int.const_mul (b0 * b0)).mono' hm.aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)
    have e1 := (SquareTrace.entry_le (P y) p.1 p.2).trans (hPb y)
    have e2 := (SquareTrace.entry_le (P y) r.1 r.2).trans (hPb y)
    have hw : 0 ≤ w y := by positivity
    simp only [g, norm_mul, norm_star, Complex.norm_real, Real.norm_of_nonneg hw]
    have hb : 0 ≤ b0 := (norm_nonneg _).trans (hPb y)
    have h3 : ‖P y p.1 p.2‖ * ‖P y r.1 r.2‖ ≤ b0 * b0 := mul_le_mul e1 e2 (norm_nonneg _) hb
    exact mul_le_mul_of_nonneg_right h3 hw
  let m := fun (p r : (A × Config d) × (A × Config d)) => ∫ y, g p r y
  -- the form along the line, for a fixed rotation
  have hrow : ∀ (c : (A × Config d) × (A × Config d) → (A × Config d) × (A × Config d) → ℂ) y,
      (sesq c (P y) (P y)).re * w y = (∑ p, ∑ r, c p r * g p r y).re := by
    intro c y
    rw [← Complex.re_mul_ofReal]
    congr 1
    simp only [sesq, Finset.sum_mul, g]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ => by ring
  have hline : ∀ (c : (A × Config d) × (A × Config d) → (A × Config d) × (A × Config d) → ℂ),
      Integrable (fun y => (∑ p, ∑ r, c p r * g p r y).re) ∧
      ∫ y, (∑ p, ∑ r, c p r * g p r y).re = (∑ p, ∑ r, c p r * m p r).re := by
    intro c
    have hi : Integrable (fun y => ∑ p, ∑ r, c p r * g p r y) :=
      integrable_finsetSum _ fun p _ => integrable_finsetSum _ fun r _ => (hg p r).const_mul _
    refine ⟨hi.re, ?_⟩
    have hre : ∫ y, (∑ p, ∑ r, c p r * g p r y).re = (∫ y, ∑ p, ∑ r, c p r * g p r y).re :=
      integral_re hi
    rw [hre, integral_finsetSum _ fun p _ => integrable_finsetSum _ fun r _ =>
      (hg p r).const_mul _]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [integral_finsetSum _ fun r _ => (hg p r).const_mul _]
    exact Finset.sum_congr rfl fun r _ => integral_const_mul _ _
  have hqV : ∀ V y, q V (P y) * w y = (∑ p, ∑ r, hc p r V * g p r y).re := by
    intro V y
    rw [quad_polar (hq V) (P y), hrow]
  -- the averaged form along the line
  have hG : ∀ y, (∫ V, q V (P y) ∂μ) * w y = (∑ p, ∑ r, Hc p r * g p r y).re := by
    intro y
    have h1 := quad_integral (Eventually.of_forall fun V => hq V) hpi (P y)
    have h2 : polar (fun X => ∫ V, q V X ∂μ) = Hc := by
      funext p r
      exact (integral_polar hpi p r).symm
    rw [h1, h2, hrow]
  -- exchange the two integrals
  let Fv := fun V => (∑ p, ∑ r, hc p r V * m p r).re
  have hFi : Integrable Fv μ := by
    have hi : Integrable (fun V => ∑ p, ∑ r, hc p r V * m p r) μ :=
      integrable_finsetSum _ fun p _ => integrable_finsetSum _ fun r _ => (hcI p r).mul_const _
    exact hi.re
  have hFint : ∫ V, Fv V ∂μ = (∑ p, ∑ r, Hc p r * m p r).re := by
    have hi : Integrable (fun V => ∑ p, ∑ r, hc p r V * m p r) μ :=
      integrable_finsetSum _ fun p _ => integrable_finsetSum _ fun r _ => (hcI p r).mul_const _
    have hre : ∫ V, Fv V ∂μ = (∫ V, ∑ p, ∑ r, hc p r V * m p r ∂μ).re := integral_re hi
    rw [hre, integral_finsetSum _ fun p _ => integrable_finsetSum _ fun r _ =>
      (hcI p r).mul_const _]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [integral_finsetSum _ fun r _ => (hcI p r).mul_const _]
    exact Finset.sum_congr rfl fun r _ => integral_mul_const _ _
  -- the averaged bound along the line
  have hGi : Integrable (fun y => (∫ V, q V (P y) ∂μ) * w y) := by
    simp_rw [hG]; exact (hline Hc).1
  have hGb : b.cd * ∫ y, (∫ V, q V (P y) ∂μ) * w y ≤ production (β • H₀) M ρ := by
    rw [← integral_const_mul]
    refine le_trans (integral_mono (hGi.const_mul _) hci fun y => ?_) hcb
    have hw : 0 ≤ w y := by positivity
    have hb := (hu (P y)).2
    have hcy : cost (β • H₀) M ρ y = loss (β • H₀) M (P y) * w y := by
      simp only [cost, P, w]; ring
    rw [hcy]
    calc b.cd * ((∫ V, q V (P y) ∂μ) * w y) = (b.cd * ∫ V, q V (P y) ∂μ) * w y := by ring
      _ ≤ loss (β • H₀) M (P y) * w y := mul_le_mul_of_nonneg_right hb hw
  have hswap : ∫ V, Fv V ∂μ = ∫ y, (∫ V, q V (P y) ∂μ) * w y := by
    rw [hFint]
    simp_rw [hG]
    exact ((hline Hc).2).symm
  obtain ⟨V, hV⟩ := exists_le_integral hFi
  refine ⟨V, ?_, ?_⟩
  · have he : (fun y => form b.filter β H₀ F
        (pulse (withSystem A (β • H₀)) (extend (rotMap V) ρ) (edgePoint y)) /
          Real.cosh (Real.pi * y) ^ 2) = fun y => (∑ p, ∑ r, hc p r V * g p r y).re := by
      funext y
      rw [← hqV V y, div_eq_mul_one_div]
      simp only [q, P, w, pulse_rotate hk V hp]
    rw [he]; exact (hline (fun p r => hc p r V)).1
  · have he : (∫ y, form b.filter β H₀ F
        (pulse (withSystem A (β • H₀)) (extend (rotMap V) ρ) (edgePoint y)) /
          Real.cosh (Real.pi * y) ^ 2) = Fv V := by
      have e1 : (fun y => form b.filter β H₀ F
          (pulse (withSystem A (β • H₀)) (extend (rotMap V) ρ) (edgePoint y)) /
            Real.cosh (Real.pi * y) ^ 2) = fun y => (∑ p, ∑ r, hc p r V * g p r y).re := by
        funext y
        rw [← hqV V y, div_eq_mul_one_div]
        simp only [q, P, w, pulse_rotate hk V hp]
      rw [e1]
      exact (hline (fun p r => hc p r V)).2
    rw [he]
    calc b.cd * Fv V ≤ b.cd * ∫ V, Fv V ∂μ := mul_le_mul_of_nonneg_left hV b.pos.le
      _ = b.cd * ∫ y, (∫ V, q V (P y) ∂μ) * w y := by rw [hswap]
      _ ≤ production (β • H₀) M ρ := hGb

end Barrier.Production
