import Barrier.OrderSelection
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.Complex.RemovableSingularity

noncomputable section
open Set Filter Topology MeasureTheory
open scoped Real
namespace Barrier.Strip

def band := {z : ℂ | z.re ∈ Icc (0:ℝ) (1/2)}

def s (z : ℂ) := Complex.sin (π*z)
def c (z : ℂ) := Complex.cos (π*z)
def numerator (f : ℂ → ℂ) (x : ℝ) (z : ℂ) := 1 - f z - (↑(x / π) : ℂ) * s z * c z

/-- Remove the pole at zero by subtracting the cotangent with the same residue. -/
def regular (f : ℂ → ℂ) (x : ℝ) (z : ℂ) :=
  dslope (dslope (numerator f x) 0) 0 z / dslope s 0 z ^ 2

theorem sine_zero {z : ℂ} (hz : z ∈ band) (he : s z = 0) : z = 0 := by
  obtain ⟨k,hk⟩ := Complex.sin_eq_zero_iff.mp he
  have hp : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [mul_comm] at hk
  have ha := mul_right_cancel₀ hp hk
  rw [ha] at hz ⊢
  change (k:ℂ).re ∈ Icc (0:ℝ) (1/2) at hz
  rw [Complex.intCast_re] at hz
  have h₁ : (0:ℤ) ≤ k := by exact_mod_cast hz.1
  have h₂ : k < 1 := by exact_mod_cast (show (k:ℝ) < 1 by linarith [hz.2])
  simp [show k = 0 by omega]

theorem s_deriv : HasDerivAt s (π:ℂ) 0 := by
  simpa [s] using! ((hasDerivAt_id' (0:ℂ)).const_mul (π:ℂ)).csin

theorem ds_ne {z : ℂ} (hz : z ∈ band) : dslope s 0 z ≠ 0 := by
  by_cases hn : z = 0
  · rw [hn,dslope_same,s_deriv.deriv]
    exact_mod_cast Real.pi_ne_zero
  have hs : s z ≠ 0 := fun he => hn (sine_zero hz he)
  rw [dslope_of_ne _ hn,slope_def_field]
  simpa [show s 0 = 0 by simp [s]] using div_ne_zero hs hn

theorem numerator_deriv {f : ℂ → ℂ} {x : ℝ} (hd : HasDerivAt f (-(x:ℂ)) 0) :
    HasDerivAt (numerator f x) 0 0 := by
  have hc := ((hasDerivAt_id' (0:ℂ)).const_mul (π:ℂ)).ccos
  have hp : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hh := ((hasDerivAt_const (0:ℂ) (1:ℂ)).sub hd).sub
    ((s_deriv.const_mul (↑(x/π) : ℂ)).mul hc)
  unfold numerator
  simp only [Pi.sub_def,Pi.mul_def] at hh
  simpa [c,s,div_mul_cancel₀ _ hp] using! hh

theorem ds_entire {f : ℂ → ℂ} (hd : Differentiable ℂ f) :
    Differentiable ℂ (dslope f 0) :=
  differentiableOn_univ.mp ((Complex.differentiableOn_dslope (univ_mem : univ ∈ 𝓝 (0:ℂ))).mpr
    hd.differentiableOn)

theorem regular_holo {f : ℂ → ℂ} (hd : Differentiable ℂ f) (x : ℝ) :
    DifferentiableOn ℂ (regular f x) band := by
  have hs : Differentiable ℂ s := by unfold s; fun_prop
  have ht : Differentiable ℂ (numerator f x) := by unfold numerator c; fun_prop
  exact (ds_entire (ds_entire ht)).differentiableOn.div
    ((ds_entire hs).pow 2).differentiableOn (fun _ hz => pow_ne_zero _ (ds_ne hz))

theorem regular_eq {f : ℂ → ℂ} {x : ℝ} (h0 : f 0 = 1) (hd : HasDerivAt f (-(x:ℂ)) 0)
    {z : ℂ} (hz : z ∈ band) (hn : z ≠ 0) :
    regular f x z = (1 - f z) / s z ^ 2 - (↑(x/π) : ℂ) * (c z / s z) := by
  have hs : s z ≠ 0 := fun he => hn (sine_zero hz he)
  rw [regular,dslope_of_ne _ hn,slope_def_field,dslope_same,(numerator_deriv hd).deriv,
    dslope_of_ne _ hn,slope_def_field,dslope_of_ne _ hn,slope_def_field,
    show numerator f x 0 = 0 by simp [numerator,h0,s],show s 0 = 0 by simp [s],numerator]
  simp only [sub_zero]
  field_simp

end Barrier.Strip

