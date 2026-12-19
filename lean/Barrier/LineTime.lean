import Barrier.LineJensen

/-! Lemma 4.4 for the time filter, complete: after one rotation V of the closed group, the
short-power errors of all filtered letters, summed over letters and integrated over labels and
|t| ≤ 1, are bounded by Hölder over the letters and `line_tests`:
Σ ≤ (Σ_{x,j} (C a_{x,j}^{2−4s})^{1/(1−2s)})^{1−2s} (production / (c_d e^{−2π}))^{2s},
with a_{x,j} = e^{1/(64b)}‖letter‖ and C depending only on s. -/

noncomputable section
open Matrix MeasureTheory Filter Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder ENNReal
open TwoD TwoD.B
namespace Barrier.Production
set_option linter.unusedSectionVars false

/-- Hölder over a finite sum with exponents 1/(1−q) and 1/q. -/
theorem sum_holder {ι : Type} (s : Finset ι) (f g : ι → ℝ≥0∞) {q : ℝ} (hq0 : 0 < q)
    (hq1 : q < 1) :
    ∑ i ∈ s, f i * g i ^ q ≤ (∑ i ∈ s, f i ^ (1 / (1 - q))) ^ (1 - q) * (∑ i ∈ s, g i) ^ q := by
  have h1 : 0 < 1 - q := by linarith
  have hpq : (1 / (1 - q)).HolderConjugate (1 / q) := by
    rw [Real.holderConjugate_iff]
    refine ⟨?_, ?_⟩
    · rw [lt_div_iff₀ h1]
      linarith
    · rw [one_div, one_div, inv_inv, inv_inv]
      ring
  have h := ENNReal.inner_le_Lp_mul_Lq s f (fun i => g i ^ q) hpq
  rw [one_div_one_div, one_div_one_div] at h
  simp_rw [← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one] at h
  exact h

/-- Lemma 4.4 for the time filter. -/
theorem time_tests {s : ℝ} (hs0 : 0 < s) (hs : s < 1/2) : ∃ C : ℝ, 0 < C ∧
    ∀ (S : Type) [Fintype S] [DecidableEq S] (d : Sites S) (𝒜 : Type) [Fintype 𝒜]
      [DecidableEq 𝒜] [Nonempty 𝒜] (bath : Bath) (b : ℝ) (hb : 0 < b),
      bath.filter = .time b hb →
      ∀ (β : ℝ) (H₀ : Alg d) (F : Tests d) (M : SuperC (Config d)) (ρ : Op (𝒜 × Config d)),
      (β • H₀).IsHermitian → regular bath β H₀ F M → FormFinite bath.filter β H₀ F →
      State ρ → ρ.PosDef →
      ∃ V : Rotations (β • H₀),
        ∑ x, ∑ j, ∫⁻ l, (∫⁻ t in Icc (-1:ℝ) 1, ENNReal.ofReal (Schatten.sn (1/s)
          (errW (withSystem 𝒜 (β • H₀)) (extend (rotMap V) ρ) (s : ℂ)
            (rotation (withSystem 𝒜 (β • H₀)) t
              (jointLetter (𝒜 := 𝒜) (.time b hb) β H₀ F x j l))) ^ 2))
              ∂labelLaw (.time b hb) ≤
        (∑ x, ∑ j, ENNReal.ofReal (C * (Real.exp (1 / (64 * b)) * ‖letter F x j‖) ^ (2 - 4*s)) ^
            (1 / (1 - 2*s))) ^ (1 - 2*s) *
          (ENNReal.ofReal (production (β • H₀) M ρ) /
            ENNReal.ofReal (bath.cd * Real.exp (-(2 * Real.pi)))) ^ (2*s) := by
  obtain ⟨C, hC, hJ⟩ := time_letter_jensen hs0 hs
  refine ⟨C, hC, fun S _ _ d 𝒜 _ _ _ bath b hb hfilt β H₀ F M ρ hk hreg hff hρ hp => ?_⟩
  rcases bath with ⟨filt, cd, hcd⟩
  simp only at hfilt
  subst hfilt
  obtain ⟨V, hV⟩ := line_tests (𝒜 := 𝒜) (b := ⟨.time b hb, cd, hcd⟩) hk hreg hff hρ hp
  refine ⟨V, ?_⟩
  obtain ⟨W, hw, _, he⟩ := extend_rot (A := 𝒜) hk V
  have hσ : (extend (rotMap V) ρ).PosDef := by
    rw [he]
    exact QIT.posDef_unitary_conj ⟨W, hw⟩ hp
  set Y : (x : S) → Labels d x → ℝ≥0∞ := fun x j =>
    ∫⁻ l, (∫⁻ t in Icc (-1:ℝ) 1, ∫⁻ y, ENNReal.ofReal (Real.exp (-(3 * Real.pi) * |y|) *
      errSq (withSystem 𝒜 (β • H₀)) (extend (rotMap V) ρ)
        (jointLetter (𝒜 := 𝒜) (.time b hb) β H₀ F x j l) y (t + y/2)))
        ∂labelLaw (.time b hb) with hY
  set f : (x : S) → Labels d x → ℝ≥0∞ := fun x j =>
    ENNReal.ofReal (C * (Real.exp (1 / (64 * b)) * ‖letter F x j‖) ^ (2 - 4*s)) with hf
  have hq0 : 0 < 2*s := by linarith
  have hq1 : 2*s < 1 := by linarith
  -- each letter
  have h1 : ∀ x j, ∫⁻ l, (∫⁻ t in Icc (-1:ℝ) 1, ENNReal.ofReal (Schatten.sn (1/s)
      (errW (withSystem 𝒜 (β • H₀)) (extend (rotMap V) ρ) (s : ℂ)
        (rotation (withSystem 𝒜 (β • H₀)) t
          (jointLetter (𝒜 := 𝒜) (.time b hb) β H₀ F x j l))) ^ 2)) ∂labelLaw (.time b hb) ≤
        f x j * Y x j ^ (2*s) := fun x j =>
    hJ S d 𝒜 b hb β H₀ F x j (extend (rotMap V) ρ) hk hσ
  -- Hölder over letters
  have h2 := sum_holder (Finset.univ : Finset (Σ x, Labels d x)) (fun p => f p.1 p.2)
    (fun p => Y p.1 p.2) hq0 hq1
  simp only [Fintype.sum_sigma] at h2
  -- line_tests
  have hc0 : 0 < cd * Real.exp (-(2 * Real.pi)) := mul_pos hcd (Real.exp_pos _)
  have h3 : ∑ x, ∑ j, Y x j ≤ ENNReal.ofReal (production (β • H₀) M ρ) /
      ENNReal.ofReal (cd * Real.exp (-(2 * Real.pi))) := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hc0).ne')
      (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    exact hV
  calc ∑ x, ∑ j, ∫⁻ l, (∫⁻ t in Icc (-1:ℝ) 1, ENNReal.ofReal (Schatten.sn (1/s)
          (errW (withSystem 𝒜 (β • H₀)) (extend (rotMap V) ρ) (s : ℂ)
            (rotation (withSystem 𝒜 (β • H₀)) t
              (jointLetter (𝒜 := 𝒜) (.time b hb) β H₀ F x j l))) ^ 2))
              ∂labelLaw (.time b hb)
      ≤ ∑ x, ∑ j, f x j * Y x j ^ (2*s) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun j _ => h1 x j
    _ ≤ (∑ x, ∑ j, f x j ^ (1 / (1 - 2*s))) ^ (1 - 2*s) * (∑ x, ∑ j, Y x j) ^ (2*s) := h2
    _ ≤ _ := by
        gcongr

end Barrier.Production
