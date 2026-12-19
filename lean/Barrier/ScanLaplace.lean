import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Topology.UniformSpace.Ascoli

/-! Port of LaneA/Laplace.lean from the released square-tori Lean project
(DOI 10.5281/zenodo.25365332): the Gaussian-damped Laplace transform of a function of
exponential growth is entire, and it vanishes identically only for the zero function
(Fourier inversion and analytic continuation). Used in the removal of the Gaussian filters
(Lemma 4.6 of the cited production estimate). -/

noncomputable section
open MeasureTheory Filter Topology Set
namespace Barrier.Scan
set_option maxHeartbeats 400000

open scoped FourierTransform
open Real

def envelope (a C : ℝ) (t : ℝ) := exp (-a * t^2 + C * |t|)

theorem envelope_int {a : ℝ} (ha : 0 < a) (C : ℝ) : Integrable (envelope a C) := by
  have hc : Continuous (envelope a C) := by unfold envelope; fun_prop
  have hi := (integrable_exp_neg_mul_sq (half_pos ha)).const_mul (exp (C^2/(2*a)))
  apply hi.mono' hc.aestronglyMeasurable
  refine Eventually.of_forall fun t => ?_
  rw [envelope,Real.norm_of_nonneg (exp_pos _).le,← Real.exp_add,Real.exp_le_exp]
  have h : 0 ≤ (C - a * |t|)^2 / (2*a) := by positivity
  have he : C^2/(2*a) + -(a/2)*t^2 - (-a*t^2+C*|t|) = (C-a*|t|)^2 / (2*a) := by
    field_simp
    rw [sub_sq,mul_pow,sq_abs]
    ring
  linarith

def damp (a : ℝ) (g : ℝ → ℂ) (x : ℝ) := Complex.exp (-a * (x:ℂ)^2) * g x
def lapInt (a : ℝ) (g : ℝ → ℂ) (z : ℂ) (x : ℝ) := Complex.exp (z * x) * damp a g x
def lap (a : ℝ) (g : ℝ → ℂ) (z : ℂ) := ∫ x : ℝ, lapInt a g z x

theorem lap_bound {g : ℝ → ℂ} {C : ℝ} (hg : ∀ x, ‖g x‖ ≤ C * exp (C * |x|))
    (a : ℝ) (z : ℂ) {M : ℝ} (hm : ‖z‖ ≤ M) (x : ℝ) :
    ‖lapInt a g z x‖ ≤ C * envelope a (M+C) x := by
  have hz : z.re * x ≤ M * |x| :=
    (le_abs_self _).trans (by rw [abs_mul]; gcongr; exact (Complex.abs_re_le_norm _).trans hm)
  have e : (- (a:ℂ) * (x:ℂ)^2).re = -a*x^2 := by norm_cast
  rw [lapInt,damp,norm_mul,norm_mul,Complex.norm_exp,Complex.norm_exp,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,e]
  calc
    _ ≤ exp (M*|x|) * (exp (-a*x^2) * (C * exp (C*|x|))) := by
      gcongr; exact hg x
    _ = _ := by rw [envelope,add_mul,Real.exp_add,Real.exp_add]; ring

theorem lap_int {g : ℝ → ℂ} {C a : ℝ} (ha : 0 < a) (hc : Continuous g)
    (hg : ∀ x, ‖g x‖ ≤ C * exp (C * |x|)) (z : ℂ) : Integrable (lapInt a g z) := by
  have ht : Continuous (lapInt a g z) := by unfold lapInt damp; fun_prop
  exact ((envelope_int ha (‖z‖+C)).const_mul C).mono' ht.aestronglyMeasurable
    (Eventually.of_forall (lap_bound hg a z le_rfl))

theorem lap_diff {g : ℝ → ℂ} {C a : ℝ} (ha : 0 < a) (hc : Continuous g)
    (hg : ∀ x, ‖g x‖ ≤ C * exp (C * |x|)) : Differentiable ℂ (lap a g) := by
  intro z
  let M := ‖z‖+1
  let F' (w : ℂ) (x : ℝ) := lapInt a g w x * x
  have ht : Continuous (F' z) := by unfold F' lapInt damp; fun_prop
  have h0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hg 0)
  have he := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := lapInt a g) (F' := F') (Metric.ball_mem_nhds z (show (0:ℝ) < 1 from one_pos))
    (Eventually.of_forall fun y => (lap_int ha hc hg y).aestronglyMeasurable)
    (lap_int ha hc hg z) ht.aestronglyMeasurable
    (Eventually.of_forall fun x w hw => show ‖F' w x‖ ≤ C * envelope a (M+C+1) x from by
      have hm : ‖w‖ ≤ M := by
        rw [Metric.mem_ball,dist_eq_norm] at hw
        unfold M
        linarith [norm_sub_norm_le w z]
      unfold F'
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      apply (mul_le_mul (lap_bound hg a w hm x) (show |x| ≤ exp |x| from
        by linarith [Real.add_one_le_exp |x|]) (abs_nonneg _) (mul_nonneg h0 (exp_pos _).le)).trans
      rw [mul_assoc,envelope,envelope,← Real.exp_add]
      exact le_of_eq (by ring_nf))
    ((envelope_int ha (M+C+1)).const_mul C)
    (Eventually.of_forall fun x w _ => by
      have hd := (((hasDerivAt_id' w).mul_const (x:ℂ)).cexp).mul_const (damp a g x)
      convert hd using 1
      · rfl
      unfold F' lapInt
      ring)
  exact he.2.differentiableAt

theorem lap_unique {g : ℝ → ℂ} {C a : ℝ} (ha : 0 < a) (hc : Continuous g)
    (hg : ∀ x, ‖g x‖ ≤ C * exp (C * |x|)) (h : lap a g = 0) : g = 0 := by
  have hf : 𝓕 (damp a g) = 0 := by
    funext w
    rw [Real.fourier_real_eq_integral_exp_smul]
    have e := congrFun h (-2*Real.pi*w*Complex.I)
    rw [lap] at e
    refine Eq.trans ?_ e
    apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    dsimp only
    rw [smul_eq_mul,lapInt]
    push_cast
    ring_nf
  have hcd : Continuous (damp a g) := by unfold damp; fun_prop
  have hid : Integrable (damp a g) := by
    have h0 : lapInt a g 0 = damp a g := by ext x; simp [lapInt]
    rw [← h0]; exact lap_int ha hc hg 0
  have he := hcd.fourierInv_fourier_eq hid (by rw [hf]; exact integrable_zero ..)
  rw [hf] at he
  funext x
  have hz := congrFun he x
  rw [Real.fourierInv_eq] at hz
  simpa [damp,Complex.exp_ne_zero] using hz.symm

theorem lap_affine {g : ℝ → ℂ} {C a : ℝ} (ha : 0 < a) (hc : Continuous g)
    (hg : ∀ x, ‖g x‖ ≤ C * exp (C * |x|)) (b d : ℂ) (hd : d ≠ 0)
    (h : ∀ t ∈ Ioo (-1:ℝ) 1, lap a g (b + d*t) = 0) : g = 0 := by
  apply lap_unique ha hc hg
  have ht : Tendsto (fun t : ℝ => b+d*t) (𝓝[≠] 0) (𝓝[≠] b) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · have hcont : Continuous (fun t : ℝ => b+d*t) := by fun_prop
      simpa using (hcont.continuousWithinAt (x := 0) (s := {0}ᶜ)).tendsto
    · filter_upwards [self_mem_nhdsWithin] with t ht'
      simp only [Set.mem_compl_iff,mem_singleton_iff] at ht' ⊢
      simpa [hd] using ht'
  have hf : AnalyticOnNhd ℂ (lap a g) univ := fun z _ => (lap_diff ha hc hg).analyticAt z
  apply hf.eq_of_frequently_eq (g := (0 : ℂ → ℂ)) (z₀ := b) analyticOnNhd_const
  apply ht.frequently
  apply Eventually.frequently
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds
    (by norm_num : (-1:ℝ) < 0) one_pos)] with t ht'
  exact h t ht'

/-- The modulated Gaussian e^{-a x² - i w x}. -/
def wave (a w x : ℝ) := Complex.exp (-(a:ℂ)*x^2 - Complex.I*w*x)
/-- The Gaussian observation of g at time t and frequency w. -/
def scan (a : ℝ) (g : ℝ → ℂ) (t w : ℝ) := ∫ x, wave a w x * g (t+x)

theorem scan_eq (a : ℝ) (g : ℝ → ℂ) (t w : ℝ) :
    scan a g t w = Complex.exp (-a*(t:ℂ)^2 + Complex.I*w*t) *
      lap a g (-Complex.I*w + (2*a:ℂ)*t) := by
  rw [scan,lap,← integral_const_mul,← integral_add_left_eq_self (fun x =>
    Complex.exp (-a*(t:ℂ)^2 + Complex.I*w*t) * lapInt a g (-Complex.I*w + (2*a:ℂ)*t) x) t]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [wave,lapInt,damp,← mul_assoc,← Complex.exp_add]
  push_cast
  ring_nf

end Barrier.Scan
