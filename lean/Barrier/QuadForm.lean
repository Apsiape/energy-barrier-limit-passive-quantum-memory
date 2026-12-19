import Statements

/-! Hermitian quadratic forms on finite matrices given by coefficient arrays, recovered by
polarization from four values per pair of matrix units. Integrals of such families are again
of this form, given integrability at the finitely many polarization matrices. This is what lets
the rotation integral and the middle-line integral be exchanged for a finite sum. -/

noncomputable section
open Matrix MeasureTheory TwoD
open scoped ComplexOrder
namespace Barrier.Quad
set_option linter.unusedSectionVars false

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Matrix unit. -/
def unit (p : ι × ι) : Op ι := Matrix.single p.1 p.2 1

theorem unit_apply (p : ι × ι) (i j : ι) : unit p i j = if p.1 = i ∧ p.2 = j then 1 else 0 := by
  simp [unit, Matrix.single_apply]

theorem expand (X : Op ι) : X = ∑ p, X p.1 p.2 • unit p := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, unit_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero, Fintype.sum_prod_type, ite_and]
  simp

def sesq (c : ι × ι → ι × ι → ℂ) (X Y : Op ι) : ℂ :=
  ∑ p, ∑ q, star (X p.1 p.2) * Y q.1 q.2 * c p q

def IsQuad (D : Op ι → ℝ) : Prop := ∃ c : ι × ι → ι × ι → ℂ, ∀ X, D X = (sesq c X X).re

/-- Polarization coefficients from four values of the form. -/
def polar (D : Op ι → ℝ) (p q : ι × ι) : ℂ :=
  (1/4 : ℂ) * ((D (unit p + unit q) : ℂ) - (D (unit p - unit q) : ℂ)
    - Complex.I * (D (unit p + Complex.I • unit q) : ℂ)
    + Complex.I * (D (unit p - Complex.I • unit q) : ℂ))

section sesq
variable (c : ι × ι → ι × ι → ℂ)

theorem sesq_add_left (X X' Y : Op ι) : sesq c (X + X') Y = sesq c X Y + sesq c X' Y := by
  simp only [sesq, Matrix.add_apply, star_add, add_mul, Finset.sum_add_distrib]

theorem sesq_add_right (X Y Y' : Op ι) : sesq c X (Y + Y') = sesq c X Y + sesq c X Y' := by
  simp only [sesq, Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

theorem sesq_smul_left (a : ℂ) (X Y : Op ι) : sesq c (a • X) Y = star a * sesq c X Y := by
  simp only [sesq, Matrix.smul_apply, smul_eq_mul, star_mul', Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring

theorem sesq_smul_right (a : ℂ) (X Y : Op ι) : sesq c X (a • Y) = a * sesq c X Y := by
  simp only [sesq, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring

theorem sesq_sub_left (X X' Y : Op ι) : sesq c (X - X') Y = sesq c X Y - sesq c X' Y := by
  rw [sub_eq_add_neg, sesq_add_left, ← neg_one_smul ℂ X', sesq_smul_left]
  simp [sub_eq_add_neg]

theorem sesq_sub_right (X Y Y' : Op ι) : sesq c X (Y - Y') = sesq c X Y - sesq c X Y' := by
  rw [sub_eq_add_neg, sesq_add_right, ← neg_one_smul ℂ Y', sesq_smul_right]
  simp [sub_eq_add_neg]

theorem sesq_unit (r s : ι × ι) : sesq c (unit r) (unit s) = c r s := by
  simp only [sesq, unit_apply]
  rw [Finset.sum_eq_single r, Finset.sum_eq_single s]
  · simp
  · intro q _ hq
    have : ¬(s.1 = q.1 ∧ s.2 = q.2) := fun h => hq (Prod.ext h.1.symm h.2.symm)
    simp [this]
  · intro h; exact absurd (Finset.mem_univ s) h
  · intro p _ hp
    have : ¬(r.1 = p.1 ∧ r.2 = p.2) := fun h => hp (Prod.ext h.1.symm h.2.symm)
    simp [this]
  · intro h; exact absurd (Finset.mem_univ r) h

theorem sesq_sum_left {T : Type} (s : Finset T) (f : T → Op ι) (Y : Op ι) :
    sesq c (∑ t ∈ s, f t) Y = ∑ t ∈ s, sesq c (f t) Y := by
  induction s using Finset.cons_induction with
  | empty => simp [sesq]
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, sesq_add_left, ih]

theorem sesq_sum_right {T : Type} (s : Finset T) (X : Op ι) (f : T → Op ι) :
    sesq c X (∑ t ∈ s, f t) = ∑ t ∈ s, sesq c X (f t) := by
  induction s using Finset.cons_induction with
  | empty => simp [sesq]
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, sesq_add_right, ih]

end sesq

theorem polar_eq {D : Op ι → ℝ} {c : ι × ι → ι × ι → ℂ} (hD : ∀ X, D X = (sesq c X X).re)
    (r s : ι × ι) : polar D r s = (c r s + star (c s r)) / 2 := by
  simp only [polar, hD, sesq_add_left, sesq_add_right, sesq_sub_left, sesq_sub_right,
    sesq_smul_left, sesq_smul_right, sesq_unit]
  apply Complex.ext <;>
    simp [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.add_im, Complex.sub_im,
      Complex.mul_im, Complex.conj_re, Complex.conj_im] <;> ring

/-- Polarization: a form with some coefficient array is given by its polar coefficients. -/
theorem quad_polar {D : Op ι → ℝ} (h : IsQuad D) (X : Op ι) :
    D X = (sesq (polar D) X X).re := by
  obtain ⟨c, hD⟩ := h
  rw [hD X]
  have e : sesq (polar D) X X = (sesq c X X + star (sesq c X X)) / 2 := by
    simp only [sesq, polar_eq hD]
    rw [star_sum]
    simp only [star_sum, star_mul', star_star]
    rw [Finset.sum_comm (f := fun q p => X q.1 q.2 * star (X p.1 p.2) * star (c q p))]
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun q _ => by ring
  rw [e]
  generalize sesq c X X = S
  rw [Complex.div_ofNat_re, Complex.add_re, Complex.star_def, Complex.conj_re]
  ring

theorem IsQuad.add {D D' : Op ι → ℝ} (h : IsQuad D) (h' : IsQuad D') :
    IsQuad (fun X => D X + D' X) := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  refine ⟨fun p q => c p q + c' p q, fun X => ?_⟩
  show D X + D' X = _
  rw [hc, hc', ← Complex.add_re]
  congr 1
  simp only [sesq, mul_add, Finset.sum_add_distrib]

theorem IsQuad.const_mul {D : Op ι → ℝ} (h : IsQuad D) (a : ℝ) :
    IsQuad (fun X => a * D X) := by
  obtain ⟨c, hc⟩ := h
  refine ⟨fun p q => (a : ℂ) * c p q, fun X => ?_⟩
  show a * D X = _
  rw [hc, ← Complex.re_ofReal_mul]
  congr 1
  simp only [sesq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring

theorem isQuad_sum {T : Type} (s : Finset T) (D : T → Op ι → ℝ) (h : ∀ t ∈ s, IsQuad (D t)) :
    IsQuad (fun X => ∑ t ∈ s, D t X) := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨fun _ _ => 0, fun X => by simp [sesq]⟩
  | cons a s ha ih =>
    simp only [Finset.sum_cons]
    exact (h a (Finset.mem_cons_self a s)).add (ih fun t ht => h t (Finset.mem_cons_of_mem ht))

/-- Composition with a linear map. -/
theorem IsQuad.comp {D : Op ι → ℝ} (h : IsQuad D) (Λ : Op κ →ₗ[ℂ] Op ι) :
    IsQuad (fun X => D (Λ X)) := by
  obtain ⟨c, hc⟩ := h
  refine ⟨fun r s => sesq c (Λ (unit r)) (Λ (unit s)), fun X => ?_⟩
  show D (Λ X) = _
  rw [hc]
  congr 1
  have hx : Λ X = ∑ r, X r.1 r.2 • Λ (unit r) := by
    conv_lhs => rw [expand X]
    rw [map_sum]
    simp only [map_smul]
  rw [hx, sesq_sum_left, sesq]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [sesq_sum_right]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [sesq_smul_left, sesq_smul_right]
  ring

section integral
variable {α : Type} [MeasurableSpace α] {μ : Measure α}

/-- The four polarization matrices of a pair of units are integrable. -/
def PolarIntegrable (k : Op ι → α → ℝ) (μ : Measure α) : Prop :=
  ∀ p q : ι × ι, Integrable (k (unit p + unit q)) μ ∧ Integrable (k (unit p - unit q)) μ ∧
    Integrable (k (unit p + Complex.I • unit q)) μ ∧ Integrable (k (unit p - Complex.I • unit q)) μ

theorem polar_integrable {k : Op ι → α → ℝ} (hi : PolarIntegrable k μ) (p q : ι × ι) :
    Integrable (fun a => polar (fun X => k X a) p q) μ := by
  obtain ⟨h1, h2, h3, h4⟩ := hi p q
  simp only [polar]
  exact (((h1.ofReal.sub h2.ofReal).sub (h3.ofReal.const_mul _)).add
    (h4.ofReal.const_mul _)).const_mul _

theorem integral_polar {k : Op ι → α → ℝ} (hi : PolarIntegrable k μ) (p q : ι × ι) :
    ∫ a, polar (fun X => k X a) p q ∂μ = polar (fun X => ∫ a, k X a ∂μ) p q := by
  obtain ⟨h1, h2, h3, h4⟩ := hi p q
  set M1 := unit p + unit q
  set M2 := unit p - unit q
  set M3 := unit p + Complex.I • unit q
  set M4 := unit p - Complex.I • unit q
  have i1 : Integrable (fun a => (k M1 a : ℂ)) μ := h1.ofReal
  have i2 : Integrable (fun a => (k M2 a : ℂ)) μ := h2.ofReal
  have i3 : Integrable (fun a => Complex.I * (k M3 a : ℂ)) μ := h3.ofReal.const_mul _
  have i4 : Integrable (fun a => Complex.I * (k M4 a : ℂ)) μ := h4.ofReal.const_mul _
  have e1 : ∫ a, ((k M1 a : ℂ) - k M2 a - Complex.I * k M3 a + Complex.I * k M4 a) ∂μ =
      ∫ a, ((k M1 a : ℂ) - k M2 a - Complex.I * k M3 a) ∂μ + ∫ a, Complex.I * (k M4 a : ℂ) ∂μ :=
    integral_add ((i1.sub i2).sub i3) i4
  have e2 : ∫ a, ((k M1 a : ℂ) - k M2 a - Complex.I * k M3 a) ∂μ =
      ∫ a, ((k M1 a : ℂ) - k M2 a) ∂μ - ∫ a, Complex.I * (k M3 a : ℂ) ∂μ :=
    integral_sub (i1.sub i2) i3
  have e3 : ∫ a, ((k M1 a : ℂ) - k M2 a) ∂μ = ∫ a, (k M1 a : ℂ) ∂μ - ∫ a, (k M2 a : ℂ) ∂μ :=
    integral_sub i1 i2
  simp only [polar]
  rw [integral_const_mul, e1, e2, e3, integral_const_mul, integral_const_mul,
    integral_complex_ofReal, integral_complex_ofReal, integral_complex_ofReal,
    integral_complex_ofReal]

/-- Integrals of a.e. quadratic families are quadratic. -/
theorem quad_integral {k : Op ι → α → ℝ} (hq : ∀ᵐ a ∂μ, IsQuad (fun X => k X a))
    (hi : PolarIntegrable k μ) :
    ∀ X, ∫ a, k X a ∂μ = (sesq (polar (fun X => ∫ a, k X a ∂μ)) X X).re := by
  intro X
  have hpt : (fun a => k X a) =ᵐ[μ] fun a => (sesq (polar (fun Y => k Y a)) X X).re := by
    filter_upwards [hq] with a ha
    exact quad_polar ha X
  have hint : ∀ p q, Integrable (fun a => star (X p.1 p.2) * X q.1 q.2 *
      polar (fun Y => k Y a) p q) μ := fun p q => (polar_integrable hi p q).const_mul _
  rw [integral_congr_ae hpt]
  have hs : Integrable (fun a => sesq (polar (fun Y => k Y a)) X X) μ := by
    simp only [sesq]
    exact integrable_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ => hint p q
  have hre : ∫ a, (sesq (polar (fun Y => k Y a)) X X).re ∂μ =
      (∫ a, sesq (polar (fun Y => k Y a)) X X ∂μ).re := integral_re hs
  rw [hre]
  congr 1
  simp only [sesq]
  rw [integral_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ => hint p q]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [integral_finsetSum _ fun q _ => hint p q]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [integral_const_mul, integral_polar hi]

theorem IsQuad.integral {k : Op ι → α → ℝ} (hq : ∀ᵐ a ∂μ, IsQuad (fun X => k X a))
    (hi : PolarIntegrable k μ) : IsQuad (fun X => ∫ a, k X a ∂μ) :=
  ⟨_, quad_integral hq hi⟩

end integral

end Barrier.Quad
