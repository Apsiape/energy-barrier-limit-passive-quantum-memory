import Barrier.ThermalCutIntegral
import Barrier.LineTests
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-! The filtered letters are uniformly bounded. A Gaussian multiplier e^{-bω²+cω} is the
Fourier transform of an integrable Gaussian of L¹ norm e^{(Re c)²/(4b)}, so the functional
calculus adCalc K of the multiplier is an average of unitary conjugations e^{isK}·e^{-isK}
with that total weight. For the time filter this gives ‖Â‖ ≤ e^{1/(64b)}‖A‖ at every label,
and for the frequency filter ‖Â‖ ≤ |c|√γ(l)‖A‖. -/

noncomputable section
open Matrix MeasureTheory Filter Topology Complex
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
open TwoD TwoD.B
namespace Barrier.Production
open SquareTrace LightCone Thermal
set_option linter.unusedSectionVars false

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem evolve_integrable {H : Op ι} (hh : H.IsHermitian) {g : ℝ → ℂ} (hg : Integrable g)
    (X : Op ι) : Integrable (fun s => g s • evolve H X s) := by
  have he : Continuous (evolve H X) :=
    continuous_iff_continuousAt.mpr fun u => (evolve_deriv _ _ u).continuousAt
  apply (hg.norm.mul_const ‖X‖).mono' (hg.aestronglyMeasurable.smul he.aestronglyMeasurable)
  exact Eventually.of_forall fun t => by
    change ‖g t • evolve H X t‖ ≤ _
    rw [norm_smul, evolve_norm hh]

theorem calc_integral {H : Op ι} (hh : H.IsHermitian) {m g : ℝ → ℂ} (hg : Integrable g)
    (hm : ∀ ω : ℝ, m ω = ∫ s : ℝ, g s * Complex.exp (Complex.I * s * ω)) (X : Op ι) :
    adCalc H m X = ∫ s, g s • evolve H X s := by
  apply EquivLike.injective (rotate hh.eigenvectorUnitary)
  ext i j
  rw [mode_calc hh, hm]
  change _ = modeL hh.eigenvectorUnitary i j (∫ s, g s • evolve H X s)
  rw [← (modeL hh.eigenvectorUnitary i j).integral_comp_comm (evolve_integrable hh hg X),
    ← integral_mul_const]
  congr 1
  funext s
  rw [map_smul, smul_eq_mul]
  change _ = g s * rotate hh.eigenvectorUnitary (evolve H X s) i j
  rw [evolve_rotate hh, modes, of_apply, mul_assoc]

theorem calc_norm {H : Op ι} (hh : H.IsHermitian) {m g : ℝ → ℂ} (hg : Integrable g)
    (hm : ∀ ω : ℝ, m ω = ∫ s : ℝ, g s * Complex.exp (Complex.I * s * ω)) (X : Op ι) :
    ‖adCalc H m X‖ ≤ (∫ s, ‖g s‖) * ‖X‖ := by
  rw [calc_integral hh hg hm, ← integral_mul_const]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  congr 1
  funext s
  rw [norm_smul, evolve_norm hh]

/-- The quadratic coefficient −1/(4b) of the Gaussian whose transform is e^{-bω²+cω}. -/
def gaussB (b : ℝ) : ℂ := ((-(1 / (4 * b)) : ℝ) : ℂ)

/-- The normalization (π/(1/(4b)))^{1/2} of the Gaussian integral. -/
def gaussP (b : ℝ) : ℂ := ((Real.pi : ℂ) / -gaussB b) ^ (1 / 2 : ℂ)

/-- The Gaussian whose Fourier transform is e^{-bω²+cω}. -/
def gaussG (b : ℝ) (c : ℂ) (s : ℝ) : ℂ :=
  Complex.exp (c ^ 2 / (4 * b)) / gaussP b *
    Complex.exp (gaussB b * s ^ 2 + (-(c * Complex.I) / (2 * b)) * s + 0)

theorem gaussB_re {b : ℝ} (hb : 0 < b) : (gaussB b).re < 0 := by
  rw [gaussB, ofReal_re]
  have : 0 < 1 / (4 * b) := by positivity
  linarith

theorem gaussP_ne {b : ℝ} (hb : 0 < b) : gaussP b ≠ 0 := by
  have hB : gaussB b ≠ 0 := fun h => by
    have := gaussB_re hb
    rw [h, zero_re] at this
    exact lt_irrefl _ this
  rw [gaussP, Ne, cpow_eq_zero_iff]
  exact fun h => div_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) (neg_ne_zero.mpr hB) h.1

theorem gauss_integrable {b : ℝ} (hb : 0 < b) (c : ℂ) : Integrable (gaussG b c) := by
  unfold gaussG
  exact (integrable_cexp_quadratic' (gaussB_re hb) _ 0).const_mul _

theorem gauss_fourier {b : ℝ} (hb : 0 < b) (c : ℂ) (ω : ℝ) :
    Complex.exp (-(b : ℂ) * ω ^ 2 + c * ω) =
      ∫ s : ℝ, gaussG b c s * Complex.exp (Complex.I * s * ω) := by
  have hb0 : (b : ℂ) ≠ 0 := ofReal_ne_zero.mpr hb.ne'
  have e1 : ∀ s : ℝ, gaussG b c s * Complex.exp (Complex.I * s * ω) =
      Complex.exp (c ^ 2 / (4 * b)) / gaussP b *
        Complex.exp (gaussB b * s ^ 2 + (-(c * Complex.I) / (2 * b) + Complex.I * ω) * s + 0) := by
    intro s
    rw [gaussG, mul_assoc, ← Complex.exp_add]
    congr 2
    ring
  simp_rw [e1]
  rw [integral_const_mul, integral_cexp_quadratic (gaussB_re hb)]
  change _ = _ / gaussP b * (gaussP b * _)
  rw [div_mul_eq_mul_div, mul_left_comm, mul_div_cancel_left₀ _ (gaussP_ne hb),
    ← Complex.exp_add]
  congr 1
  have hsq : (-(c * Complex.I) / (2 * b) + Complex.I * ω) ^ 2 = -((ω : ℂ) - c / (2 * b)) ^ 2 := by
    rw [show -(c * Complex.I) / (2 * b) + Complex.I * ω = Complex.I * ((ω : ℂ) - c / (2 * b)) by
      ring, mul_pow, I_sq, neg_one_mul]
  rw [hsq, gaussB]
  push_cast
  field_simp
  ring

theorem sq_split (x y b : ℝ) (hb : 0 < b) :
    ((x : ℂ) + y * Complex.I) ^ 2 / (4 * b) + (0 - ((y / (2 * b) : ℝ) : ℂ) ^ 2 / (4 * gaussB b)) =
      ((x ^ 2 / (4 * b) : ℝ) : ℂ) + ((x * y / (2 * b) : ℝ) : ℂ) * Complex.I := by
  have hb0 : (b : ℂ) ≠ 0 := ofReal_ne_zero.mpr hb.ne'
  simp only [gaussB]
  push_cast
  field_simp
  ring_nf
  simp only [I_sq]
  ring

theorem gauss_l1 {b : ℝ} (hb : 0 < b) (c : ℂ) :
    ∫ s, ‖gaussG b c s‖ = Real.exp (c.re ^ 2 / (4 * b)) := by
  let q : ℝ → ℝ := fun s => -(1 / (4 * b)) * s ^ 2 + (c.im / (2 * b)) * s
  have hz : ∀ s : ℝ, gaussB b * s ^ 2 + (-(c * Complex.I) / (2 * b)) * s + 0 =
      ((q s : ℝ) : ℂ) + ((-(c.re / (2 * b)) * s : ℝ) : ℂ) * Complex.I := by
    intro s
    conv_lhs => rw [← Complex.re_add_im c]
    simp only [q, gaussB]
    push_cast
    linear_combination (-((c.im : ℂ) * s / (2 * b))) * I_sq
  have hn : ∀ s, ‖gaussG b c s‖ = ‖Complex.exp (c ^ 2 / (4 * b)) / gaussP b‖ * Real.exp (q s) := by
    intro s
    rw [gaussG, norm_mul, Complex.norm_exp, hz]
    congr 2
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
  have hint : ((∫ s, Real.exp (q s) : ℝ) : ℂ) =
      gaussP b * Complex.exp (0 - ((c.im / (2 * b) : ℝ) : ℂ) ^ 2 / (4 * gaussB b)) := by
    rw [← integral_complex_ofReal]
    have : ∀ s : ℝ, ((Real.exp (q s) : ℝ) : ℂ) =
        Complex.exp (gaussB b * s ^ 2 + ((c.im / (2 * b) : ℝ) : ℂ) * s + 0) := by
      intro s
      rw [ofReal_exp]
      congr 1
      simp only [q, gaussB]
      push_cast
      ring
    simp_rw [this]
    exact integral_cexp_quadratic (gaussB_re hb) _ _
  have hpos : 0 ≤ ∫ s, Real.exp (q s) := integral_nonneg fun s => (Real.exp_pos _).le
  have hval : ∫ s, Real.exp (q s) =
      ‖gaussP b * Complex.exp (0 - ((c.im / (2 * b) : ℝ) : ℂ) ^ 2 / (4 * gaussB b))‖ := by
    rw [← hint, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpos]
  simp_rw [hn]
  rw [integral_const_mul, hval, ← norm_mul, div_mul_eq_mul_div, mul_left_comm,
    mul_div_cancel_left₀ _ (gaussP_ne hb), ← Complex.exp_add, Complex.norm_exp]
  congr 1
  have he := sq_split c.re c.im b hb
  rw [Complex.re_add_im] at he
  rw [he]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]

theorem gauss_calc {H : Op ι} (hh : H.IsHermitian) {b : ℝ} (hb : 0 < b) (κ c : ℂ)
    {m : ℝ → ℂ} (hm : ∀ ω : ℝ, m ω = κ * Complex.exp (-(b : ℂ) * ω ^ 2 + c * ω)) (X : Op ι) :
    ‖adCalc H m X‖ ≤ ‖κ‖ * Real.exp (c.re ^ 2 / (4 * b)) * ‖X‖ := by
  have hg : Integrable (fun s => κ * gaussG b c s) := (gauss_integrable hb c).const_mul κ
  refine (calc_norm hh hg (fun ω => ?_) X).trans (le_of_eq ?_)
  · rw [hm, gauss_fourier hb c ω, ← integral_const_mul]
    congr 1
    funext s
    ring
  · congr 1
    simp_rw [norm_mul]
    rw [integral_const_mul, gauss_l1 hb c]

/-- The uniform size of the filter multiplier at label l: e^{1/(64b)} for the time filter and
|c|√γ(l) for the frequency filter. -/
def filterSize : FilterData → ℝ → ℝ
  | .time b _, _ => Real.exp (1 / (64 * b))
  | .frequency _ _ c _ γ _ _, l => ‖c‖ * Real.sqrt (γ l)

theorem mult_norm (f : FilterData) {K : Op ι} (hk : K.IsHermitian) (β l : ℝ) (A : Op ι) :
    ‖adCalc K (fun x => mult β l x f) A‖ ≤ filterSize f l * ‖A‖ := by
  cases f with
  | time b hb =>
    have h := gauss_calc hk hb 1 (((-1/4 : ℝ) : ℂ) + ((l / β : ℝ) : ℂ) * Complex.I)
      (m := fun x => mult β l x (.time b hb))
      (fun ω => by
        simp only [mult, one_mul]
        congr 1
        push_cast
        ring) A
    have hre : (((-1/4 : ℝ) : ℂ) + ((l / β : ℝ) : ℂ) * Complex.I).re = -1/4 := by
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
    rw [hre, norm_one, one_mul] at h
    refine h.trans (le_of_eq ?_)
    simp only [filterSize]
    congr 2
    ring
  | frequency b hb c hc γ hγ hbd =>
    have h := gauss_calc hk hb (c * (Real.sqrt (γ l) : ℂ) * (Real.exp (-(b * β ^ 2 * l ^ 2)) : ℂ))
      ((2 * b * β * l : ℝ) : ℂ) (m := fun x => mult β l x (.frequency b hb c hc γ hγ hbd))
      (fun ω => by
        simp only [mult, ofReal_exp]
        rw [mul_assoc (c * _), ← Complex.exp_add]
        congr 2
        push_cast
        ring) A
    refine h.trans (le_of_eq ?_)
    rw [norm_mul, norm_mul, Complex.norm_of_nonneg (Real.sqrt_nonneg _),
      Complex.norm_of_nonneg (Real.exp_pos _).le, Complex.ofReal_re, mul_assoc (‖c‖ * _),
      ← Real.exp_add]
    have hb0 : b ≠ 0 := hb.ne'
    rw [show -(b * β ^ 2 * l ^ 2) + (2 * b * β * l) ^ 2 / (4 * b) = 0 by field_simp; ring,
      Real.exp_zero, mul_one]
    rfl

variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
variable {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜]

/-- Every filtered joint letter is bounded by the filter size times the letter. -/
theorem jointLetter_norm (f : FilterData) (β : ℝ) {H : Alg d} (hk : (β • H).IsHermitian)
    (F : Tests d) (x : S) (j : Labels d x) (l : ℝ) :
    ‖jointLetter (𝒜 := 𝒜) f β H F x j l‖ ≤ filterSize f l * ‖letter F x j‖ :=
  (NonUnitalStarAlgHom.norm_apply_le (QIT.oneKron (X := 𝒜) (Y := Config d))
    (adCalc (β • H) (fun x' => mult β l x' f) (letter F x j))).trans (mult_norm f hk β l _)

end Barrier.Production
