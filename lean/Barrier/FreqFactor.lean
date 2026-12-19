import Barrier.LinePoint
import Barrier.TestBasis

/-! The frequency weight factors out of every frequency-filtered letter. The functional
calculus is linear in the multiplier, so the frequency letter at label l is c√γ(l) times the
letter filtered by the bare Gaussian e^{−b(ω−βl)²}, and the middle-line error square and the
short-power error scale by |c|²γ(l) and |c|√γ(l). No regularity of γ is used. -/

noncomputable section
open Matrix MeasureTheory Filter Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder ENNReal
open TwoD TwoD.B
namespace Barrier.Production
open SquareTrace Thermal
set_option linter.unusedSectionVars false

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem errW_smul (K σ : Op ι) (w κ : ℂ) (A : Op ι) :
    errW K σ w (κ • A) = κ • errW K σ w A := by
  simp only [errW, gam, Matrix.smul_mul, Matrix.mul_smul, smul_sub]

theorem errSq_smul (J σ Q : Op ι) (κ : ℂ) (y v : ℝ) :
    errSq J σ (κ • Q) y v = ‖κ‖ ^ 2 * errSq J σ Q y v := by
  unfold errSq
  rw [map_smul, errW_smul, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    trace_smul, smul_eq_mul]
  have hk : star κ * κ = ((‖κ‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_pow]
    exact Complex.conj_mul' κ
  rw [hk, Complex.re_ofReal_mul]

theorem adCalc_const_mul {K : Op ι} (hk : K.IsHermitian) (κ : ℂ) (m : ℝ → ℂ) (A : Op ι) :
    adCalc K (fun ω => κ * m ω) A = κ • adCalc K m A := by
  apply EquivLike.injective (rotate hk.eigenvectorUnitary)
  ext i j
  rw [mode_calc hk, map_smul, Matrix.smul_apply, mode_calc hk, smul_eq_mul]
  simp only [mul_assoc]

variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
variable {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜]

/-- The letter filtered by the bare Gaussian e^{−b(ω−βl)²}. -/
def freqLetter (b β l : ℝ) (H : Alg d) (F : Tests d) (x : S) (j : Labels d x) :
    Op (𝒜 × Config d) :=
  withSystem 𝒜 (adCalc (β • H) (fun ω => ((Real.exp (-b * (ω - β * l) ^ 2) : ℝ) : ℂ))
    (letter F x j))

theorem jointLetter_freq {b : ℝ} (hb : 0 < b) (c : ℂ) (hc : c ≠ 0) (γ : ℝ → ℝ)
    (hγ : ∀ x, 0 ≤ γ x) (hbd : ∃ a C : ℝ, 0 < a ∧ ∀ x ∈ Set.Icc (-1 : ℝ) 1, a ≤ γ x ∧ γ x ≤ C)
    {β : ℝ} {H : Alg d} (hk : (β • H).IsHermitian) (F : Tests d) (x : S) (j : Labels d x)
    (l : ℝ) :
    jointLetter (𝒜 := 𝒜) (.frequency b hb c hc γ hγ hbd) β H F x j l =
      (c * (Real.sqrt (γ l) : ℂ)) • freqLetter (𝒜 := 𝒜) b β l H F x j := by
  unfold jointLetter freqLetter
  have hm : (fun x' => mult β l x' (.frequency b hb c hc γ hγ hbd)) =
      fun ω => (c * (Real.sqrt (γ l) : ℂ)) * ((Real.exp (-b * (ω - β * l) ^ 2) : ℝ) : ℂ) := rfl
  rw [hm, adCalc_const_mul hk]
  unfold withSystem
  rw [map_smul]

theorem freq_norm_sq (c : ℂ) {γ : ℝ → ℝ} (hγ : ∀ x, 0 ≤ γ x) (l : ℝ) :
    ‖c * (Real.sqrt (γ l) : ℂ)‖ ^ 2 = ‖c‖ ^ 2 * γ l := by
  rw [norm_mul, Complex.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (hγ l)]

/-- The middle-line error square of a frequency letter is |c|²γ(l) times that of the bare
Gaussian letter. -/
theorem errSq_freq {b : ℝ} (hb : 0 < b) (c : ℂ) (hc : c ≠ 0) (γ : ℝ → ℝ)
    (hγ : ∀ x, 0 ≤ γ x) (hbd : ∃ a C : ℝ, 0 < a ∧ ∀ x ∈ Set.Icc (-1 : ℝ) 1, a ≤ γ x ∧ γ x ≤ C)
    {β : ℝ} {H : Alg d} (hk : (β • H).IsHermitian) (F : Tests d) (x : S) (j : Labels d x)
    (l : ℝ) (J σ : Op (𝒜 × Config d)) (y v : ℝ) :
    errSq J σ (jointLetter (𝒜 := 𝒜) (.frequency b hb c hc γ hγ hbd) β H F x j l) y v =
      ‖c‖ ^ 2 * γ l * errSq J σ (freqLetter (𝒜 := 𝒜) b β l H F x j) y v := by
  rw [jointLetter_freq hb c hc γ hγ hbd hk, errSq_smul, freq_norm_sq c hγ]

/-- The short-power error of a frequency letter is |c|√γ(l) times that of the bare Gaussian
letter. -/
theorem sn_freq {b : ℝ} (hb : 0 < b) (c : ℂ) (hc : c ≠ 0) (γ : ℝ → ℝ)
    (hγ : ∀ x, 0 ≤ γ x) (hbd : ∃ a C : ℝ, 0 < a ∧ ∀ x ∈ Set.Icc (-1 : ℝ) 1, a ≤ γ x ∧ γ x ≤ C)
    {β : ℝ} {H : Alg d} (hk : (β • H).IsHermitian) (F : Tests d) (x : S) (j : Labels d x)
    (l : ℝ) (J σ : Op (𝒜 × Config d)) (w : ℂ) (t p : ℝ) (hp : 1 < p) :
    Schatten.sn p (errW J σ w (rotation J t
        (jointLetter (𝒜 := 𝒜) (.frequency b hb c hc γ hγ hbd) β H F x j l))) =
      ‖c‖ * Real.sqrt (γ l) *
        Schatten.sn p (errW J σ w (rotation J t (freqLetter (𝒜 := 𝒜) b β l H F x j))) := by
  rw [jointLetter_freq hb c hc γ hγ hbd hk, map_smul, errW_smul, Schatten.sn_csmul hp, norm_mul,
    Complex.norm_of_nonneg (Real.sqrt_nonneg _)]

omit [Fintype S] [DecidableEq S] in
theorem calc_cont {ι : Type} [Fintype ι] [DecidableEq ι] {K : Op ι} (hk : K.IsHermitian)
    {m : ℝ → ℝ → ℂ} (hm : ∀ ω, Continuous fun l => m l ω) (A : Op ι) :
    Continuous fun l => adCalc K (m l) A := by
  set U := hk.eigenvectorUnitary
  have e : ∀ l, adCalc K (m l) A = (U : Op ι) *
      (Matrix.of fun i j => m l (hk.eigenvalues i - hk.eigenvalues j) * rotate U A i j) *
        (U : Op ι)ᴴ := fun l => by
    apply EquivLike.injective (rotate U)
    rw [undo_rotate]
    ext i j
    rw [mode_calc hk]
    rfl
  simp_rw [e]
  have hc : Continuous fun l => (Matrix.of fun i j =>
      m l (hk.eigenvalues i - hk.eigenvalues j) * rotate U A i j : Op ι) :=
    continuous_matrix fun i j => by
      simp only [of_apply]
      exact (hm _).mul continuous_const
  exact (continuous_const.mul hc).mul continuous_const

theorem withSystem_cont :
    Continuous (fun X : Op (Config d) => withSystem 𝒜 X) :=
  LinearMap.continuous_of_finiteDimensional
    (QIT.oneKron (X := 𝒜) (Y := Config d)).toAlgHom.toLinearMap

/-- The time-filtered joint letters depend continuously on the label. -/
theorem jointLetter_time_cont {b : ℝ} (hb : 0 < b) {β : ℝ} {H : Alg d}
    (hk : (β • H).IsHermitian) (F : Tests d) (x : S) (j : Labels d x) :
    Continuous fun l => jointLetter (𝒜 := 𝒜) (.time b hb) β H F x j l :=
  withSystem_cont.comp (calc_cont (m := fun l ω => mult β l ω (.time b hb)) hk
    (fun ω => by simp only [mult]; fun_prop) (letter F x j))

/-- The bare Gaussian letters depend continuously on the label. -/
theorem freqLetter_cont (b : ℝ) {β : ℝ} {H : Alg d} (hk : (β • H).IsHermitian) (F : Tests d)
    (x : S) (j : Labels d x) :
    Continuous fun l => freqLetter (𝒜 := 𝒜) b β l H F x j :=
  withSystem_cont.comp (calc_cont
    (m := fun l ω => ((Real.exp (-b * (ω - β * l) ^ 2) : ℝ) : ℂ)) hk
    (fun ω => by fun_prop) (letter F x j))

end Barrier.Production
