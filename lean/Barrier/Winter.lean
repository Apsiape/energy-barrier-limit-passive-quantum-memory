import Barrier.Flags

noncomputable section
open Matrix TwoD
open scoped Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

/-- The zero-mass branch can have any normalized state. -/
theorem normalize_or {X ρ : Op A} (hp : X.PosSemidef) (h : State ρ)
    {t : ℝ} (ht : (trace X).re = t) : ∃ τ : Op A, State τ ∧ t • τ = X := by
  have hz : trace X = (t : ℂ) := by
    apply Complex.ext
    · exact ht
    · exact (Complex.nonneg_iff.mp hp.trace_nonneg).2.symm
  have hn : 0 ≤ t := ht ▸ (Complex.nonneg_iff.mp hp.trace_nonneg).1
  by_cases he : t = 0
  · have hx : X = 0 := hp.trace_eq_zero_iff.mp (by rw [hz,he,Complex.ofReal_zero])
    exact ⟨ρ,h,by rw [he,zero_smul,hx]⟩
  refine ⟨t⁻¹ • X, ⟨(smul_nonneg (inv_nonneg.mpr hn) hp.nonneg).posSemidef,?_⟩,
    smul_inv_smul₀ he X⟩
  rw [trace_smul,Complex.real_smul,hz,Complex.ofReal_inv,inv_mul_cancel₀ (by exact_mod_cast he)]

theorem conditional_binary {ρ σ G : Op (A × B)} (h : State ρ) (g : State σ)
    {t : ℝ} (ht : 0 ≤ t) (he : ρ + t • σ = G) :
    conditional ρ + t * conditional σ ≤ (1+t) * conditional ((1+t)⁻¹ • G) ∧
    (1+t) * conditional ((1+t)⁻¹ • G) ≤ conditional ρ + t * conditional σ +
      (1+t) * Real.binEntropy (t/(1+t)) := by
  have hd : 0 < 1+t := by linarith
  let p : Prior 2 := ⟨![(1+t)⁻¹,t/(1+t)], by
    intro i
    fin_cases i <;> simp <;> positivity, by
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one]
    field_simp⟩
  let f : Fin 2 → Op (A × B) := ![ρ,σ]
  have hf (i) : State (f i) := by fin_cases i <;> [exact h; exact g]
  have ha : average p f = (1+t)⁻¹ • G := by
    rw [average,Fin.sum_univ_two, ← he,smul_add,smul_smul]
    change (1+t)⁻¹ • ρ + (t/(1+t)) • σ = _
    rw [div_eq_mul_inv,mul_comm t]
  have hs : shannon p = Real.binEntropy (t/(1+t)) := by
    rw [shannon, Fin.sum_univ_two,Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    change Real.negMulLog ((1+t)⁻¹) + Real.negMulLog (t/(1+t)) = _
    rw [show 1-t/(1+t) = (1+t)⁻¹ by field_simp; ring,add_comm]
  obtain ⟨h₁,h₂⟩ := conditional_mix p f hf
  rw [ha,Fin.sum_univ_two] at h₁ h₂
  rw [hs] at h₂
  have he' : (1+t) * (p.p 0 * conditional (f 0) + p.p 1 * conditional (f 1)) =
      conditional ρ + t * conditional σ := by
    change (1+t) * ((1+t)⁻¹ * conditional ρ + t/(1+t) * conditional σ) = _
    field_simp
  have hu := mul_le_mul_of_nonneg_left h₂ hd.le
  rw [mul_add,he'] at hu
  exact ⟨he' ▸ mul_le_mul_of_nonneg_left h₁ hd.le,hu⟩

/-- Conditional entropy continuity from SSA with the dimension of the
changed register alone. The bound is valid without a faithfulness hypothesis. -/
theorem conditional_continuity {ρ σ : Op (A × B)} (h : State ρ) (g : State σ) :
    |conditional ρ - conditional σ| ≤ omegaD (Fintype.card B) (variation ρ σ) := by
  obtain ⟨G,hg,hg',hs,hr⟩ := common_upper h g
  obtain ⟨τ,hτ,ht⟩ := normalize_or (sub_nonneg.mpr hg).posSemidef h hr
  obtain ⟨υ,hυ,hu⟩ := normalize_or (sub_nonneg.mpr hg').posSemidef g hs
  have hv := variation_nonneg h g
  obtain ⟨h₁,h₂⟩ := conditional_binary h hτ hv (show ρ + variation ρ σ • τ = G by
    rw [ht,add_sub_cancel])
  obtain ⟨h₃,h₄⟩ := conditional_binary g hυ hv (show σ + variation ρ σ • υ = G by
    rw [hu,add_sub_cancel])
  obtain ⟨hl,hr'⟩ := conditional_bounds hτ
  obtain ⟨hl',hr''⟩ := conditional_bounds hυ
  rw [omegaD,abs_le]
  constructor <;> linarith [mul_le_mul_of_nonneg_left hl hv, mul_le_mul_of_nonneg_left hr' hv,
    mul_le_mul_of_nonneg_left hl' hv, mul_le_mul_of_nonneg_left hr'' hv]

end Barrier
