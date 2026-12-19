import Barrier.RemoveSum

/-! The Fourier step of Lemma 4.6 (removing the Gaussian filters) of the cited production
estimate. A dual pairing of the error of a rotated filtered letter is the Gaussian average
of the same pairing for the unfiltered letter at shifted times. For a Gaussian multiplier
e^{-bω² + (r + iq)ω} the average is, up to the constant `gaussG b c q`, the observation
`Scan.scan (1/(4b)) G (t + q) (r/(2b))` of the scalar signal G. -/

noncomputable section
open Matrix MeasureTheory Filter Topology Set Complex
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open TwoD TwoD.B
namespace Barrier.Production
set_option linter.unusedSectionVars false

open Schatten LightCone

variable {ι : Type} [Fintype ι] [DecidableEq ι] {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜]

theorem errW_add (K σ : Op ι) (w : ℂ) (A B : Op ι) :
    errW K σ w (A + B) = errW K σ w A + errW K σ w B := by
  simp only [errW, gam, Matrix.add_mul, Matrix.mul_add]
  abel

theorem rot_add (K : Op ι) (t v : ℝ) (Z : Op ι) :
    rotation K t (rotation K v Z) = rotation K (t + v) Z := by
  simp only [rotation_flow, Matrix.mul_assoc, flow_mul_flow, ← flow_add]
  push_cast
  ring_nf

theorem rot_zero (K Z : Op ι) : rotation K 0 Z = Z := by
  rw [rotation_flow]
  simp

/-- The dual pairing of the error of a rotated joint operator, as a continuous linear map. -/
def obsCLM (𝒜 : Type) [Fintype 𝒜] [DecidableEq 𝒜] (K σ : Op (𝒜 × ι)) (w : ℂ) (t : ℝ)
    (Y : Op (𝒜 × ι)) : Op ι →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X => trace (errW K σ w (rotation K t (withSystem 𝒜 X)) * Y)
      map_add' := fun X X' => by
        simp only [withSystem, map_add, errW_add, Matrix.add_mul, trace_add]
      map_smul' := fun c X => by
        simp only [withSystem, map_smul, errW_smul, Matrix.smul_mul, trace_smul,
          RingHom.id_apply] }

theorem obsCLM_apply (K σ : Op (𝒜 × ι)) (w : ℂ) (t : ℝ) (Y : Op (𝒜 × ι)) (X : Op ι) :
    obsCLM 𝒜 K σ w t Y X = trace (errW K σ w (rotation K t (withSystem 𝒜 X)) * Y) := rfl

/-- A pairing of a filtered letter is the average of the pairings at shifted times. -/
theorem obs_integral {K : Op ι} (hk : K.IsHermitian) {m g : ℝ → ℂ} (hg : Integrable g)
    (hm : ∀ ω : ℝ, m ω = ∫ s : ℝ, g s * Complex.exp (Complex.I * s * ω))
    (σ Y : Op (𝒜 × ι)) (w : ℂ) (t : ℝ) (X : Op ι) :
    trace (errW (withSystem 𝒜 K) σ w (rotation (withSystem 𝒜 K) t
        (withSystem 𝒜 (adCalc K m X))) * Y) =
      ∫ v, g v * trace (errW (withSystem 𝒜 K) σ w
        (rotation (withSystem 𝒜 K) (t + v) (withSystem 𝒜 X)) * Y) := by
  rw [← obsCLM_apply, calc_integral hk hg hm X,
    ← ContinuousLinearMap.integral_comp_comm _ (evolve_integrable hk hg X)]
  congr 1
  funext v
  rw [map_smul, smul_eq_mul, obsCLM_apply, evolve_rot, withSystem_rotation, rot_add]

/-- The Gaussian at its centre. -/
theorem gauss_center {b : ℝ} (hb : 0 < b) (r q : ℝ) :
    gaussG b ((r : ℂ) + q * Complex.I) q = ((Real.exp (r ^ 2 / (4 * b)) : ℝ) : ℂ) / gaussP b := by
  have hb0 : (b : ℂ) ≠ 0 := ofReal_ne_zero.mpr hb.ne'
  rw [gaussG, div_mul_eq_mul_div, ← Complex.exp_add, ofReal_exp]
  congr 2
  simp only [gaussB]
  push_cast
  field_simp
  ring_nf
  rw [I_sq]
  ring

/-- A shifted Gaussian is the centred value times the modulated Gaussian `Scan.wave`. -/
theorem gauss_shift {b : ℝ} (hb : 0 < b) (r q x : ℝ) :
    gaussG b ((r : ℂ) + q * Complex.I) (x + q) =
      gaussG b ((r : ℂ) + q * Complex.I) q * Scan.wave (1 / (4 * b)) (r / (2 * b)) x := by
  have hb0 : (b : ℂ) ≠ 0 := ofReal_ne_zero.mpr hb.ne'
  rw [gaussG, gaussG, Scan.wave, mul_assoc, ← Complex.exp_add]
  congr 2
  simp only [gaussB]
  push_cast
  field_simp
  ring_nf
  rw [I_sq]
  ring

theorem gaussP_norm_pos {b : ℝ} (hb : 0 < b) : 0 < ‖gaussP b‖ := norm_pos_iff.mpr (gaussP_ne hb)

/-- The Gaussian average of a scalar signal is the Gaussian observation at the centre. -/
theorem gauss_scan {b : ℝ} (hb : 0 < b) (r q : ℝ) (κ : ℂ) (G : ℝ → ℂ) (t : ℝ) :
    ∫ v, (κ * gaussG b ((r : ℂ) + q * Complex.I) v) * G (t + v) =
      κ * gaussG b ((r : ℂ) + q * Complex.I) q *
        Scan.scan (1 / (4 * b)) G (t + q) (r / (2 * b)) := by
  rw [← integral_add_right_eq_self _ q, Scan.scan, ← integral_const_mul]
  congr 1
  funext x
  rw [gauss_shift hb, show t + (x + q) = t + q + x by ring]
  ring

end Barrier.Production
