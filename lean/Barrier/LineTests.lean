import Barrier.LineShear

/-! Lemma 4.4 of the cited production estimate, first part, complete: after one rotation of the
closed group, the summed square Hilbert–Schmidt norms of the joint errors of all filtered
letters, integrated over |t| ≤ 1, the labels, and the middle line with weight e^{-3π|y|}, are
bounded by e^{2π}·production / c_d. -/

noncomputable section
open Matrix MeasureTheory Filter Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder ENNReal
open TwoD TwoD.B
namespace Barrier.Production
open Quad
set_option linter.unusedSectionVars false

variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
variable {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜]

theorem quad_all_integrable {ι α : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace α]
    {μ : Measure α} {k : Op ι → α → ℝ} (hq : ∀ a, IsQuad (fun X => k X a))
    (hi : PolarIntegrable k μ) (X : Op ι) : Integrable (k X) μ := by
  have he : k X = fun a => (sesq (polar (fun Y => k Y a)) X X).re :=
    funext fun a => quad_polar (hq a) X
  rw [he]
  simp only [sesq]
  exact (integrable_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ =>
    (polar_integrable hi p q).const_mul _).re

theorem inner_all {f : FilterData} {β : ℝ} {H : Alg d} {F : Tests d}
    (hf : FormFinite f β H F) (x : S) (j : Labels d x) :
    ∀ᵐ l ∂labelLaw f, ∀ X : Op (𝒜 × Config d), Integrable (fun v => ∑ a, ∑ b,
      partition β H * kernel f β H (letter F x j) (block X a b) l v) := by
  have hall : ∀ᵐ l ∂labelLaw f, PolarIntegrable (fun (X : Op (𝒜 × Config d)) v => ∑ a, ∑ b,
      partition β H * kernel f β H (letter F x j) (block X a b) l v) volume := by
    unfold PolarIntegrable
    rw [ae_all_iff]; intro p
    rw [ae_all_iff]; intro q
    filter_upwards [inner_integrable hf x j (unit p + unit q),
      inner_integrable hf x j (unit p - unit q),
      inner_integrable hf x j (unit p + Complex.I • unit q),
      inner_integrable hf x j (unit p - Complex.I • unit q)] with l h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  filter_upwards [hall] with l hl
  exact quad_all_integrable (fun v => lineK_pointwise_quad x j l v) hl

theorem flow_cont {ι : Type} [Fintype ι] [DecidableEq ι] (K : Op ι) : Continuous (flow K) :=
  continuous_iff_continuousAt.mpr fun z =>
    (hasDerivAt_exp_smul_const K z).differentiableAt.continuousAt

/-- The square Hilbert–Schmidt norm of the joint error on the middle line. -/
def errSq {ι : Type} [Fintype ι] [DecidableEq ι] (J σ Q : Op ι) (y v : ℝ) : ℝ :=
  (trace ((errW J σ (edgePoint y) (rotation J (v - y/2) Q))ᴴ *
    errW J σ (edgePoint y) (rotation J (v - y/2) Q))).re

theorem errSq_nonneg {ι : Type} [Fintype ι] [DecidableEq ι] (J σ Q : Op ι) (y v : ℝ) :
    0 ≤ errSq J σ Q y v := by
  unfold errSq
  exact (Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self _).trace_nonneg).1

theorem errSq_cont {ι : Type} [Fintype ι] [DecidableEq ι] (J σ Q : Op ι) :
    Continuous (Function.uncurry (errSq J σ Q)) := by
  have he : Continuous (fun p : ℝ × ℝ => edgePoint p.1) := edgePoint_cont.comp continuous_fst
  have hm : Continuous (fun p : ℝ × ℝ => mpow σ (edgePoint p.1)) :=
    (DoubleCut.power_cont σ).comp continuous_fst
  have hs : Continuous (fun p : ℝ × ℝ => (((p.2 - p.1/2 : ℝ)) : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_snd.sub (continuous_fst.div_const 2))
  have hr : Continuous (fun p : ℝ × ℝ => rotation J (p.2 - p.1/2) Q) := by
    simp only [rotation_flow]
    exact (((flow_cont J).comp (continuous_const.mul hs)).mul continuous_const).mul
      ((flow_cont J).comp (continuous_const.mul hs).neg)
  have hg : Continuous (fun p : ℝ × ℝ => gam J (edgePoint p.1) (rotation J (p.2 - p.1/2) Q)) := by
    simp only [gam]
    exact (((flow_cont J).comp he).mul hr).mul ((flow_cont J).comp he.neg)
  have hE : Continuous (fun p : ℝ × ℝ => errW J σ (edgePoint p.1) (rotation J (p.2 - p.1/2) Q)) := by
    simp only [errW]
    exact (hr.mul hm).sub (hm.mul hg)
  exact Complex.continuous_re.comp ((hE.matrix_conjTranspose.mul hE).matrix_trace)

/-- The filtered letter on the joint system. -/
def jointLetter (f : FilterData) (β : ℝ) (H : Alg d) (F : Tests d) (x : S) (j : Labels d x)
    (l : ℝ) : Op (𝒜 × Config d) :=
  withSystem 𝒜 (adCalc (β • H) (fun x' => mult β l x' f) (letter F x j))

/-- Lemma 4.4, first part. -/
theorem line_tests {b : Bath} {β : ℝ} {H₀ : Alg d} {F : Tests d} {M : SuperC (Config d)}
    {ρ : Op (𝒜 × Config d)} (hk : (β • H₀).IsHermitian) (h : regular b β H₀ F M)
    (hf : FormFinite b.filter β H₀ F) (hρ : State ρ) (hp : ρ.PosDef) :
    ∃ V : Rotations (β • H₀),
      ENNReal.ofReal (b.cd * Real.exp (-(2 * Real.pi))) *
        ∑ x, ∑ j, ∫⁻ l, (∫⁻ t in Icc (-1:ℝ) 1, ∫⁻ y, ENNReal.ofReal
          (Real.exp (-(3 * Real.pi) * |y|) *
            errSq (withSystem 𝒜 (β • H₀)) (extend (rotMap V) ρ)
              (jointLetter b.filter β H₀ F x j l) y (t + y/2))) ∂labelLaw b.filter ≤
      ENNReal.ofReal (production (β • H₀) M ρ) := by
  let := config_ne d
  obtain ⟨V, hi1, hi2, hb⟩ := line_split hk h hf hρ hp
  refine ⟨V, ?_⟩
  set σ := extend (rotMap V) ρ
  set J := withSystem 𝒜 (β • H₀)
  let w : ℝ → ℝ := fun y => 1 / Real.cosh (Real.pi * y) ^ 2
  -- the integrand of lineK on the line
  have hlk : ∀ x j y l, lineK b.filter β H₀ F x j (pulse J σ (edgePoint y)) l =
      ∫ v, errSq J σ (jointLetter b.filter β H₀ F x j l) y v / Real.cosh (2 * Real.pi * v) := by
    intro x j y l
    rw [lineK_pulse hk x j σ y l]
    rfl
  have hpt : ∀ x j y l v, ∑ a, ∑ b', partition β H₀ *
      kernel b.filter β H₀ (letter F x j) (block (pulse J σ (edgePoint y)) a b') l v =
      errSq J σ (jointLetter b.filter β H₀ F x j l) y v / Real.cosh (2 * Real.pi * v) := by
    intro x j y l v
    have hc : Real.cosh (2 * Real.pi * v) ≠ 0 := (Real.cosh_pos _).ne'
    rw [eq_div_iff hc]
    have hj := joint_kernel hk b.filter (letter F x j) σ y l v
    rw [Finset.sum_mul]
    simp only [Finset.sum_mul]
    exact hj
  -- the shear at almost every label
  have hsh : ∀ x j, ∀ᵐ l ∂labelLaw b.filter,
      ENNReal.ofReal (Real.exp (-(2 * Real.pi))) *
        ∫⁻ t in Icc (-1:ℝ) 1, ∫⁻ y, ENNReal.ofReal (Real.exp (-(3 * Real.pi) * |y|) *
          errSq J σ (jointLetter b.filter β H₀ F x j l) y (t + y/2)) ≤
      ENNReal.ofReal (∫ y, lineK b.filter β H₀ F x j (pulse J σ (edgePoint y)) l * w y) := by
    intro x j
    filter_upwards [inner_all (𝒜 := 𝒜) hf x j, hi1 x j] with l hl hl1
    have hv : ∀ y, Integrable (fun v => errSq J σ (jointLetter b.filter β H₀ F x j l) y v /
        Real.cosh (2 * Real.pi * v)) := by
      intro y
      have := hl (pulse J σ (edgePoint y))
      simp_rw [hpt] at this
      exact this
    have hy : Integrable (fun y => (∫ v, errSq J σ (jointLetter b.filter β H₀ F x j l) y v /
        Real.cosh (2 * Real.pi * v)) * (1 / Real.cosh (Real.pi * y) ^ 2)) := by
      simp_rw [← hlk]
      exact hl1
    have hs := shear (errSq_cont J σ (jointLetter b.filter β H₀ F x j l))
      (errSq_nonneg J σ _) hv hy
    simp_rw [hlk]
    exact hs
  -- integrate over labels and sum
  have hnn : ∀ x j y l, 0 ≤ lineK b.filter β H₀ F x j (pulse J σ (edgePoint y)) l * w y := by
    intro x j y l
    rw [hlk]
    exact mul_nonneg (integral_nonneg fun v => div_nonneg (errSq_nonneg _ _ _ _ _)
      (Real.cosh_pos _).le) (by positivity)
  have hl : ∀ x j, ENNReal.ofReal (Real.exp (-(2 * Real.pi))) *
      ∫⁻ l, (∫⁻ t in Icc (-1:ℝ) 1, ∫⁻ y, ENNReal.ofReal (Real.exp (-(3 * Real.pi) * |y|) *
          errSq J σ (jointLetter b.filter β H₀ F x j l) y (t + y/2))) ∂labelLaw b.filter ≤
      ENNReal.ofReal (∫ l, (∫ y, lineK b.filter β H₀ F x j (pulse J σ (edgePoint y)) l * w y)
        ∂labelLaw b.filter) := by
    intro x j
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ofReal_integral_eq_lintegral_ofReal (hi2 x j)
        (Eventually.of_forall fun l => integral_nonneg fun y => hnn x j y l)]
    exact lintegral_mono_ae (hsh x j)
  have hI : ∀ x j, 0 ≤ ∫ l, (∫ y, lineK b.filter β H₀ F x j (pulse J σ (edgePoint y)) l * w y)
      ∂labelLaw b.filter :=
    fun x j => integral_nonneg fun l => integral_nonneg fun y => hnn x j y l
  calc ENNReal.ofReal (b.cd * Real.exp (-(2 * Real.pi))) *
        ∑ x, ∑ j, ∫⁻ l, (∫⁻ t in Icc (-1:ℝ) 1, ∫⁻ y, ENNReal.ofReal
          (Real.exp (-(3 * Real.pi) * |y|) *
            errSq J σ (jointLetter b.filter β H₀ F x j l) y (t + y/2))) ∂labelLaw b.filter
      = ENNReal.ofReal b.cd * ∑ x, ∑ j, ENNReal.ofReal (Real.exp (-(2 * Real.pi))) *
          ∫⁻ l, (∫⁻ t in Icc (-1:ℝ) 1, ∫⁻ y, ENNReal.ofReal
          (Real.exp (-(3 * Real.pi) * |y|) *
            errSq J σ (jointLetter b.filter β H₀ F x j l) y (t + y/2))) ∂labelLaw b.filter := by
        rw [ENNReal.ofReal_mul b.pos.le, mul_assoc, Finset.mul_sum]
        simp only [Finset.mul_sum]
    _ ≤ ENNReal.ofReal b.cd * ∑ x, ∑ j, ENNReal.ofReal (∫ l,
          (∫ y, lineK b.filter β H₀ F x j (pulse J σ (edgePoint y)) l * w y) ∂labelLaw b.filter) :=
        by gcongr with x _ j _; exact hl x j
    _ = ENNReal.ofReal (b.cd * ∑ x, ∑ j, ∫ l,
          (∫ y, lineK b.filter β H₀ F x j (pulse J σ (edgePoint y)) l * w y) ∂labelLaw b.filter) := by
        rw [ENNReal.ofReal_mul b.pos.le, ENNReal.ofReal_sum_of_nonneg fun x _ =>
          Finset.sum_nonneg fun j _ => hI x j]
        congr 1
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [ENNReal.ofReal_sum_of_nonneg fun j _ => hI x j]
    _ ≤ ENNReal.ofReal (production (β • H₀) M ρ) := ENNReal.ofReal_le_ofReal hb

end Barrier.Production
