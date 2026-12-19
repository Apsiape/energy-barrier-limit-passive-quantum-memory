import Barrier.FreeEnergy
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder ComplexConjugate
open TwoD TwoD.B
namespace Barrier.Production
open Schatten
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]
  {K H U : Op S} {β t u v T : ℝ} {P : Propagator S} {L : ℝ → SuperC S}

variable {f : ℝ → Op A} {D : Op A}

def payment (K D ρ : Op A) := (trace (D * (QIT.mlog ρ + K))).re

theorem slope_interval (K : Op A) (h : State (f u)) (hp : (f u).PosDef)
    (g : State (f t)) (gp : (f t).PosDef) :
    slope (free K ∘ f) t u ∈
      uIcc (payment K (slope f t u) (f t)) (payment K (slope f t u) (f u)) := by
  have hl := supporting K h hp g gp
  have hr := supporting' K h hp g gp
  simp only [slope_def_module,Function.comp_apply,payment,smul_mul_assoc,trace_smul,
    Complex.real_smul,Complex.re_ofReal_mul,smul_eq_mul]
  rcases le_total 0 (u-t)⁻¹ with hx|hx
  · exact Set.mem_uIcc_of_le (mul_le_mul_of_nonneg_left hl hx) (mul_le_mul_of_nonneg_left hr hx)
  · rw [uIcc_comm]
    exact Set.mem_uIcc_of_le (mul_le_mul_of_nonpos_left hr hx) (mul_le_mul_of_nonpos_left hl hx)

theorem log_curve {s : Set ℝ} (hc : ContinuousOn f s) (hp : ∀ t ∈ s, (f t).PosDef) :
    ContinuousOn (fun t => QIT.mlog (f t)) s :=
  CFC.continuousOn_log.comp hc (fun t ht => ⟨(hp t ht).isHermitian,(hp t ht).isUnit⟩)

theorem free_deriv (K : Op A) (h : ∀ t ∈ Icc u v, State (f t))
    (hp : ∀ t ∈ Icc u v, (f t).PosDef) (hc : ContinuousOn f (Icc u v))
    (ht : t ∈ Ioo u v) (hd : HasDerivAt f D t) :
    HasDerivAt (free K ∘ f) (payment K D (f t)) t := by
  have ht' : t ∈ Icc u v := Ioo_subset_Icc_self ht
  have hh := Icc_mem_nhds ht.1 ht.2
  have hs := hasDerivAt_iff_tendsto_slope.mp hd
  have hl := ((log_curve hc hp).continuousAt hh).tendsto.mono_left
    (nhdsWithin_le_nhds (s := {t}ᶜ))
  have H₁ : Tendsto (fun x => payment K (slope f t x) (f t)) (𝓝[≠] t)
      (𝓝 (payment K D (f t))) :=
    Complex.continuous_re.continuousAt.tendsto.comp
      ((trCLM A).continuous.continuousAt.tendsto.comp (hs.mul tendsto_const_nhds))
  have H₂ : Tendsto (fun x => payment K (slope f t x) (f x)) (𝓝[≠] t)
      (𝓝 (payment K D (f t))) :=
    Complex.continuous_re.continuousAt.tendsto.comp
      ((trCLM A).continuous.continuousAt.tendsto.comp (hs.mul (hl.add tendsto_const_nhds)))
  have hi : ∀ᶠ x in 𝓝[≠] t, slope (free K ∘ f) t x ∈
      uIcc (payment K (slope f t x) (f t)) (payment K (slope f t x) (f x)) := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds hh] with x hx
    exact slope_interval K (h x hx) (hp x hx) (h t ht') (hp t ht')
  rw [hasDerivAt_iff_tendsto_slope]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using H₁.min H₂)
    (by simpa using H₁.max H₂) (hi.mono fun _ h => h.1) (hi.mono fun _ h => h.2)

end Barrier.Production

