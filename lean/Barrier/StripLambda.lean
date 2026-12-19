import Barrier.DualFamily
import Barrier.RectCauchy
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! The strip interpolation of Lemma 4.4 at a fixed scale λ > 0: Cauchy's estimate on the strip
applied to e^{w² - 2w log λ} tr(E_w(A) D_w), with D_w the analytic dual family of E_s(A). -/

noncomputable section
open Matrix TwoD MeasureTheory Complex
open scoped Matrix.Norms.L2Operator ComplexOrder
namespace Barrier.Production
open Schatten
set_option linter.unusedSectionVars false

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem entry_of_diff {f : ℂ → Op ι} (hf : Differentiable ℂ f) : EntryDiff f := by
  intro i j
  let φ : Op ι →ₗ[ℂ] ℂ :=
    { toFun := fun M => M i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact (LinearMap.toContinuousLinearMap φ).differentiable.comp hf

theorem trace_norm_le (X : Op ι) : ‖trace X‖ ≤ Fintype.card ι * ‖X‖ := by
  unfold Matrix.trace
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i, ‖Matrix.diag X i‖ ≤ ∑ _i : ι, ‖X‖ :=
        Finset.sum_le_sum fun i _ => SquareTrace.entry_le X i i
    _ = Fintype.card ι * ‖X‖ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem errW_diff (K σ A : Op ι) : Differentiable ℂ (fun w => errW K σ w A) := by
  have hf : ∀ M : Op ι, Differentiable ℂ (flow M) :=
    fun M z => (hasDerivAt_exp_smul_const M z).differentiableAt
  have hn : Differentiable ℂ (fun w : ℂ => flow K (-w)) := (hf K).comp differentiable_neg
  unfold errW gam mpow
  exact ((differentiable_const A).mul (hf _)).sub
    ((hf _).mul (((hf K).mul (differentiable_const A)).mul hn))

theorem errW_strip [Nonempty ι] {K σ : Op ι} (hk : K.IsHermitian) (A : Op ι) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℂ, w.re ∈ Set.Icc (0:ℝ) (1/2) → ‖errW K σ w A‖ ≤ C := by
  obtain ⟨b1, hb1⟩ := (flow_strip (log_herm σ)).bound
  obtain ⟨b2, hb2⟩ := (flow_strip hk).bound
  obtain ⟨b3, hb3⟩ := (flow_strip hk.neg).bound
  have h0 : 0 ≤ b1 := (norm_nonneg _).trans (hb1 0 (by simp))
  have h2 : 0 ≤ b2 := (norm_nonneg _).trans (hb2 0 (by simp))
  have h3 : 0 ≤ b3 := (norm_nonneg _).trans (hb3 0 (by simp))
  refine ⟨‖A‖ * b1 + b1 * (b2 * ‖A‖ * b3), by positivity, fun w hw => ?_⟩
  have e1 := hb1 w hw
  have e2 := hb2 w hw
  have e3 : ‖flow K (-w)‖ ≤ b3 := by rw [← flow_neg]; exact hb3 w hw
  unfold errW gam mpow
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left e1 (norm_nonneg _))
  · refine (norm_mul_le _ _).trans (mul_le_mul e1 ?_ (norm_nonneg _) h0)
    refine (norm_mul_le _ _).trans (mul_le_mul ?_ e3 (norm_nonneg _) (by positivity))
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right e2 (norm_nonneg _))

theorem gauss_factor (w : ℂ) (l : ℝ) :
    ‖Complex.exp (w^2 - 2 * w * l)‖ = Real.exp (w.re^2 - w.im^2 - 2 * w.re * l) := by
  rw [Complex.norm_exp]
  congr 1
  simp [sq, Complex.mul_re]

theorem hs_le_card (X : Op ι) : hs X ≤ Fintype.card ι * ‖X‖ := by
  have h1 : hsSq X ≤ (Fintype.card ι * ‖X‖) ^ 2 := by
    rw [Example.hs_entries]
    calc ∑ j, ∑ i, ‖X i j‖^2 ≤ ∑ _j : ι, ∑ _i : ι, ‖X‖^2 :=
          Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ =>
            pow_le_pow_left₀ (norm_nonneg _) (SquareTrace.entry_le X i j) 2
      _ = (Fintype.card ι : ℝ)^2 * ‖X‖^2 := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
      _ = (Fintype.card ι * ‖X‖)^2 := by ring
  unfold hs
  calc Real.sqrt (hsSq X) ≤ Real.sqrt ((Fintype.card ι * ‖X‖)^2) := Real.sqrt_le_sqrt h1
    _ = Fintype.card ι * ‖X‖ := Real.sqrt_sq (by positivity)

/-- The strip interpolation at a fixed scale λ. -/
theorem strip_lambda [Nonempty ι] {s : ℝ} (hs0 : 0 < s) (hs' : s < 1/2) {K σ : Op ι}
    (hk : K.IsHermitian) (hσ : σ.PosDef) (A : Op ι) {lam : ℝ} (hl : 0 < lam) :
    2 * Real.pi * (Real.exp (s^2 - 2 * s * Real.log lam) * sn (1/s) (errW K σ (s : ℂ) A)) ≤
      (1/s) * (2 * ‖A‖ * Real.sqrt Real.pi) +
      (1/(1/2 - s)) * (Real.exp (1/4 - Real.log lam) *
        ∫ y : ℝ, Real.exp (-y^2) * hs (errW K σ ((1/2 : ℝ) + y * I) A)) := by
  set p := 1/s with hpdef
  set q := 1/(1 - s) with hqdef
  have hp1 : 1 < p := by rw [hpdef, lt_div_iff₀ hs0]; linarith
  have hq0 : 0 < q := by rw [hqdef]; apply div_pos one_pos; linarith
  have hpq : p.HolderConjugate q := by
    rw [Real.holderConjugate_iff]
    refine ⟨hp1, ?_⟩
    rw [hpdef, hqdef]; field_simp; ring
  obtain ⟨Y, hY, htr⟩ := trace_witness hpq (errW K σ (s : ℂ) A)
  obtain ⟨U, V, a, hu, hv, ha, hsum, rfl⟩ := hY
  have hqs : ((1 - 1/q : ℝ) : ℂ) = (s : ℂ) := by rw [hqdef]; push_cast; field_simp; ring
  let D := dualFam U V a q
  let E := fun w : ℂ => errW K σ w A
  let F := fun w : ℂ => Complex.exp (w^2 - 2 * w * Real.log lam) * trace (E w * D w)
  have hFd : Differentiable ℂ F :=
    (Complex.differentiable_exp.comp (by fun_prop)).mul
      (((entry_of_diff (errW_diff K σ A)).mul (dualFam_entry U V a q)).trace)
  -- a uniform Gaussian bound on the strip
  have ha1 : ∀ i, a i ≤ 1 := by
    intro i
    have h1 : a i ^ q ≤ 1 := (Finset.single_le_sum (f := fun j => a j ^ q)
      (fun j _ => Real.rpow_nonneg (ha j) _) (Finset.mem_univ i)).trans hsum
    by_contra h
    push_neg at h
    have := Real.one_lt_rpow h hq0
    linarith
  have hDb : ∀ w : ℂ, 0 ≤ (1 - w).re → ‖D w‖ ≤ 1 := by
    intro w hw
    refine mul_contraction (mul_contraction hu (diagonal_contract _ fun i => ?_)) hv
    exact strand_bound (ha1 i) (by positivity) hw (ha i)
  obtain ⟨CE, hCE, hE⟩ := errW_strip (σ := σ) hk A
  set M := Real.exp (1/4 + |Real.log lam|) * (Fintype.card ι * CE)
  have hM : ∀ x y : ℝ, 0 ≤ x → x ≤ 1/2 → ‖F (x + y * I)‖ ≤ M * Real.exp (-y^2) := by
    intro x y hx hx'
    have hre : ((x : ℂ) + y * I).re = x := by simp
    have him : ((x : ℂ) + y * I).im = y := by simp
    have hw : ((x : ℂ) + y * I).re ∈ Set.Icc (0:ℝ) (1/2) := by rw [hre]; exact ⟨hx, hx'⟩
    have hD := hDb ((x : ℂ) + y * I) (by simp; linarith)
    simp only [F, norm_mul, gauss_factor, hre, him]
    have ht : ‖trace (E (↑x + ↑y * I) * D (↑x + ↑y * I))‖ ≤ Fintype.card ι * CE := by
      refine (trace_norm_le _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      exact (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left hD (norm_nonneg _)).trans
        (by rw [mul_one]; exact hE _ hw))
    have he : Real.exp (x^2 - y^2 - 2 * x * Real.log lam) ≤
        Real.exp (1/4 + |Real.log lam|) * Real.exp (-y^2) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have h1 : x^2 ≤ 1/4 := by nlinarith
      have h2 : -(2 * x * Real.log lam) ≤ |Real.log lam| := by
        have := neg_abs_le (Real.log lam)
        have := le_abs_self (Real.log lam)
        nlinarith
      linarith
    calc Real.exp (x^2 - y^2 - 2 * x * Real.log lam) * ‖trace (E (↑x + ↑y * I) * D (↑x + ↑y * I))‖
        ≤ (Real.exp (1/4 + |Real.log lam|) * Real.exp (-y^2)) * (Fintype.card ι * CE) :=
          mul_le_mul he ht (norm_nonneg _) (by positivity)
      _ = M * Real.exp (-y^2) := by ring
  -- the two edges
  have hFc : Continuous F := hFd.continuous
  have hgi : Integrable (fun y : ℝ => M * Real.exp (-y^2)) := by
    have := (integrable_exp_neg_mul_sq (b := 1) one_pos).const_mul M
    simpa using this
  have hi0 : Integrable (fun y : ℝ => ‖F (y * I)‖) := by
    refine hgi.mono' (hFc.comp (by fun_prop)).norm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => ?_)
    rw [norm_norm]
    simpa using hM 0 y le_rfl (by norm_num)
  have hi1 : Integrable (fun y : ℝ => ‖F ((1/2 : ℝ) + y * I)‖) := by
    refine hgi.mono' (hFc.comp (by fun_prop)).norm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => ?_)
    rw [norm_norm]
    exact hM (1/2) y (by norm_num) le_rfl
  have hc := Rect.strip_cauchy hFd hs0 hs' hM hi0 hi1
  -- left edge
  have hL : ∫ y : ℝ, ‖F (y * I)‖ ≤ 2 * ‖A‖ * Real.sqrt Real.pi := by
    have hb : ∀ y : ℝ, ‖F (y * I)‖ ≤ 2 * ‖A‖ * Real.exp (-y^2) := by
      intro y
      simp only [F, norm_mul, gauss_factor]
      have hre : ((y : ℂ) * I).re = 0 := by simp
      have him : ((y : ℂ) * I).im = y := by simp
      rw [hre, him]
      have ht := (dual_left hu hv ha hq0 hsum (w := (y : ℂ) * I) hre (E ((y : ℂ) * I))).trans
        (errW_left hk A y)
      calc Real.exp (0^2 - y^2 - 2 * 0 * Real.log lam) * ‖trace (E (↑y * I) * D (↑y * I))‖
          ≤ Real.exp (-y^2) * (2 * ‖A‖) := by
            apply mul_le_mul (le_of_eq (by ring_nf)) ht (norm_nonneg _) (Real.exp_pos _).le
        _ = 2 * ‖A‖ * Real.exp (-y^2) := by ring
    calc ∫ y : ℝ, ‖F (y * I)‖ ≤ ∫ y : ℝ, 2 * ‖A‖ * Real.exp (-y^2) :=
          integral_mono hi0 ((integrable_exp_neg_mul_sq (b := 1) one_pos).const_mul (2 * ‖A‖) |>.congr
            (Filter.Eventually.of_forall fun y => by simp)) hb
      _ = 2 * ‖A‖ * Real.sqrt Real.pi := by
          rw [integral_const_mul]
          have := integral_gaussian 1
          simp only [one_mul, div_one, neg_mul] at this
          rw [show (fun y : ℝ => Real.exp (-y^2)) = fun y => Real.exp (-y^2) from rfl, this]
  -- right edge
  have hR : ∫ y : ℝ, ‖F ((1/2 : ℝ) + y * I)‖ ≤ Real.exp (1/4 - Real.log lam) *
      ∫ y : ℝ, Real.exp (-y^2) * hs (errW K σ ((1/2 : ℝ) + y * I) A) := by
    have hb : ∀ y : ℝ, ‖F ((1/2 : ℝ) + y * I)‖ ≤ Real.exp (1/4 - Real.log lam) *
        (Real.exp (-y^2) * hs (errW K σ ((1/2 : ℝ) + y * I) A)) := by
      intro y
      simp only [F, norm_mul, gauss_factor]
      have hre : (((1/2 : ℝ) : ℂ) + y * I).re = 1/2 := by simp
      have him : (((1/2 : ℝ) : ℂ) + y * I).im = y := by simp
      rw [hre, him]
      have ht := dual_mid hu hv ha hq0 hsum hre (E (((1/2 : ℝ) : ℂ) + y * I))
      calc Real.exp ((1/2)^2 - y^2 - 2 * (1/2) * Real.log lam) *
            ‖trace (E (((1/2 : ℝ) : ℂ) + y * I) * D (((1/2 : ℝ) : ℂ) + y * I))‖
          ≤ Real.exp ((1/2)^2 - y^2 - 2 * (1/2) * Real.log lam) *
              hs (errW K σ ((1/2 : ℝ) + y * I) A) :=
            mul_le_mul_of_nonneg_left ht (Real.exp_pos _).le
        _ = Real.exp (1/4 - Real.log lam) *
              (Real.exp (-y^2) * hs (errW K σ ((1/2 : ℝ) + y * I) A)) := by
            rw [← mul_assoc, ← Real.exp_add]; ring_nf
    have hint : Integrable (fun y : ℝ => Real.exp (-y^2) * hs (errW K σ ((1/2 : ℝ) + y * I) A)) := by
      have hcont : Continuous (fun y : ℝ => hs (errW K σ ((1/2 : ℝ) + y * I) A)) :=
        Real.continuous_sqrt.comp (hsSq_continuous.comp ((errW_diff K σ A).continuous.comp
          (by fun_prop)))
      refine ((integrable_exp_neg_mul_sq (b := 1) one_pos).const_mul
        (Fintype.card ι * CE)).mono' ((Real.continuous_exp.comp (by fun_prop)).mul hcont).aestronglyMeasurable
        (Filter.Eventually.of_forall fun y => ?_)
      have hw : (((1/2 : ℝ) : ℂ) + y * I).re ∈ Set.Icc (0:ℝ) (1/2) := by simp
      have h1 := (hs_le_card _).trans (mul_le_mul_of_nonneg_left (hE _ hw) (by positivity))
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Example.hs_nn _))]
      simp only [one_mul, neg_mul]
      nlinarith [Real.exp_pos (-y^2), Example.hs_nn (errW K σ ((1/2 : ℝ) + y * I) A)]
    calc ∫ y : ℝ, ‖F ((1/2 : ℝ) + y * I)‖ ≤ ∫ y : ℝ, Real.exp (1/4 - Real.log lam) *
          (Real.exp (-y^2) * hs (errW K σ ((1/2 : ℝ) + y * I) A)) :=
          integral_mono hi1 (hint.const_mul _) hb
      _ = _ := integral_const_mul _ _
  -- the value at s
  have hFs : ‖F s‖ = Real.exp (s^2 - 2 * s * Real.log lam) * sn (1/s) (errW K σ (s : ℂ) A) := by
    have hD : D (s : ℂ) = U * SquareTrace.realDiag a * V := by
      rw [← hqs]; exact dualFam_at ha hq0
    simp only [F, norm_mul, gauss_factor]
    rw [hD]
    have e : E (s : ℂ) = errW K σ (s : ℂ) A := rfl
    rw [e, htr, Complex.norm_real, Real.norm_of_nonneg (nonneg _ _)]
    simp [hpdef]
  rw [hFs] at hc
  calc 2 * Real.pi * (Real.exp (s^2 - 2 * s * Real.log lam) * sn (1/s) (errW K σ (s : ℂ) A))
      ≤ (1/s) * (∫ y : ℝ, ‖F (y * I)‖) + (1/(1/2 - s)) * ∫ y : ℝ, ‖F ((1/2 : ℝ) + y * I)‖ := hc
    _ ≤ _ := by
        gcongr

end Barrier.Production
