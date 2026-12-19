import Barrier.RecoverGram
/- Adapted from LaneB/SmearError of the square-tori release, DOI 10.5281/zenodo.25365332. -/
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
open TwoD TwoD.B
namespace Barrier.Thermal.Visible
open LightCone Schatten SquareTrace
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]


def longCost (ε r : ℝ) := ε * momentCost 0 0 + 2 * Real.exp (-r) * momentCost (1/2) 0

def fits (a r : ℝ) := 2*(a+r) ≤ (1-Real.cos (1/2))*Real.exp r

theorem kernel_saving {a r t : ℝ} (ha : fits a r) (ht : r ≤ |t|) :
    ‖lineK 0 t‖ * Real.exp a ≤ Real.exp (-r) * ‖lineK (1/2) t‖ := by
  have hg : Real.exp r ≤ 2*Real.cosh t := by
    apply (Real.exp_le_exp.mpr ht).trans
    rw [Real.cosh_eq]
    rcases le_total 0 t with h|h
    · rw [abs_of_nonneg h]
      linarith [Real.exp_pos (-t)]
    rw [abs_of_nonpos h]
    linarith [Real.exp_pos t]
  have hj := (show 2*(a+r) ≤ _ from ha).trans
    (mul_le_mul_of_nonneg_left hg (sub_nonneg.mpr (Real.cos_le_one (1/2))))
  rw [lineK,lineK,cutKernel_norm,cutKernel_norm,Real.cos_zero,mul_one,div_mul_eq_mul_div,
    ← mul_div_assoc,← Real.exp_add,← Real.exp_add]
  apply div_le_div_of_nonneg_right _ normalizer_pos.le
  rw [Real.exp_le_exp]
  linarith

theorem long_bound {ε a r : ℝ} (he : 0 ≤ ε) (ha : fits a r) (M : E →L[ℂ] F)
    {f : ℝ → E} {Y : F} (hi : Integrable (fun t : ℝ => lineK 0 t • f t))
    (hs : ∀ t, |t| ≤ r → ‖M (f t)-Y‖ ≤ ε)
    (hl : ∀ t, r ≤ |t| → ‖M (f t)-Y‖ ≤ 2*Real.exp a) :
    ‖M (smearAt 0 f)-Y‖ ≤ longCost ε r := by
  have hy : |(0:ℝ)| ≤ 1/2 := by norm_num
  have hb : |(1:ℝ)/2| ≤ 1/2 := by norm_num
  have h1 : (∫ t, lineK 0 t • Y) = Y := by rw [integral_smul_const,lineK_mass hy,one_smul]
  have h2 : M (smearAt 0 f)-Y = ∫ t, lineK 0 t • (M (f t)-Y) := by
    rw [smearAt,← M.integral_comp_comm hi]
    have hi' := M.integrable_comp hi
    simp_rw [map_smul] at hi' ⊢
    simp_rw [smul_sub]
    rw [integral_sub hi' ((lineK_integrable hy).smul_const Y),h1]
  have h₀ := (lineK_integrable hy).norm.const_mul ε
  have h₁ := (lineK_integrable hb).norm.const_mul (2*Real.exp (-r))
  rw [h2]
  apply (norm_integral_le_of_norm_le (h₀.add h₁) ?_).trans_eq
  · simp only [Pi.add_apply]
    rw [integral_add h₀ h₁,integral_const_mul,integral_const_mul]
    simp only [longCost,momentCost,zero_mul,Real.exp_zero,mul_one]
  filter_upwards with t
  rw [Pi.add_apply,norm_smul]
  rcases le_total |t| r with ht|ht
  · apply (mul_le_mul_of_nonneg_left (hs _ ht) (norm_nonneg _)).trans
    rw [mul_comm _ ε]
    exact le_add_of_nonneg_right (by positivity)
  apply (mul_le_mul_of_nonneg_left (hl _ ht) (norm_nonneg _)).trans
  apply le_add_of_nonneg_of_le (by positivity)
  rw [mul_left_comm, mul_assoc]
  exact mul_le_mul_of_nonneg_left (kernel_saving ha ht) (by norm_num)

end Barrier.Thermal.Visible


