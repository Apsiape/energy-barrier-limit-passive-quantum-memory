import Statements
/- Basis and channel proofs from square-tori Foundation/{Basis,Example}. -/
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
open TwoD
namespace Barrier.Example
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

def halfRoot : ℂ := (Real.sqrt (1/2) : ℝ)
theorem halfRoot_star : star halfRoot = halfRoot := by simp [halfRoot]
theorem halfRoot_sq : halfRoot^2 = 1/2 := by
  unfold halfRoot
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

def coeff {n : ℕ} (i j : Fin n) : ℂ :=
  if i = j then 1 else if i < j then halfRoot else halfRoot * Complex.I

def coeff' {n : ℕ} (i j : Fin n) : ℂ :=
  if i = j then 0 else star (coeff i j)

def standardTest {n : ℕ} (p : Fin n × Fin n) : Op (Fin n) :=
  Matrix.single p.1 p.2 (coeff p.1 p.2) + Matrix.single p.2 p.1 (coeff' p.1 p.2)

theorem standard_hermitian {n : ℕ} (p : Fin n × Fin n) :
    (standardTest p).IsHermitian := by
  rcases p with ⟨i,j⟩
  by_cases h : i = j
  · subst j
    simp [IsHermitian, standardTest, coeff, coeff', conjTranspose_single]
  · simp [IsHermitian, standardTest, coeff', h, conjTranspose_single, add_comm]

theorem coeff_norm {n : ℕ} {i j : Fin n} (h : i ≠ j) :
    coeff i j * coeff' i j + coeff' i j * coeff i j = 1 := by
  rw [coeff', ite_eq_right h, coeff, ite_eq_right h]
  have hh := halfRoot_sq
  have hi := Complex.I_sq
  split
  · rw [halfRoot_star]
    linear_combination 2 * hh
  · simp only [star_mul', halfRoot_star, Complex.star_def, Complex.conj_I]
    linear_combination -2 * Complex.I^2 * hh - hi

theorem coeff_reverse {n : ℕ} {i j : Fin n} (h : i ≠ j) :
    coeff i j * coeff j i + coeff' i j * coeff' j i = 0 := by
  rcases lt_or_gt_of_ne h with hlt|hlt
  · simp [coeff', coeff, h, h.symm, hlt, not_lt.mpr hlt.le, halfRoot_star]
  · simp [coeff', coeff, h, h.symm, hlt, not_lt.mpr hlt.le, halfRoot_star]

theorem standard_orthogonal {n : ℕ} (p q : Fin n × Fin n) :
    trace (standardTest p * standardTest q) = if p = q then 1 else 0 := by
  rcases p with ⟨i,j⟩
  rcases q with ⟨k,l⟩
  simp only [standardTest, add_mul, trace_add, trace_single_mul,
    Matrix.add_apply, Matrix.single_apply, smul_eq_mul, Prod.mk.injEq]
  by_cases h : i = k ∧ j = l
  · obtain ⟨rfl,rfl⟩ := h
    by_cases he : i = j
    · subst j; simp [coeff, coeff']
    · simpa [he, Ne.symm he] using coeff_norm he
  · by_cases g : i = l ∧ j = k
    · obtain ⟨rfl,rfl⟩ := g
      have he : i ≠ j := fun hij => h ⟨hij,hij.symm⟩
      simpa [he, he.symm] using coeff_reverse he
    · have h' : ¬(k = i ∧ l = j) := fun he => h ⟨he.1.symm,he.2.symm⟩
      have g' : ¬(k = j ∧ l = i) := fun he => g ⟨he.2.symm,he.1.symm⟩
      simp [h,h',g', show ¬(l = i ∧ k = j) from fun he => g' he.symm,
        show ¬(l = j ∧ k = i) from fun he => h' he.symm]

def testIndex (d : Sites S) (x : S) : Labels d x ≃ Local d x × Local d x :=
  Fintype.equivOfCardEq (by simp [Labels, Local, pow_two])

def standardTests (d : Sites S) : Tests d where
  F x i := standardTest (testIndex d x i)
  herm _ _ := standard_hermitian _
  ortho x i j := by rw [standard_orthogonal]; simp

theorem tests_exist (d : Sites S) : Nonempty (Tests d) := ⟨standardTests d⟩

def emptyTerms (d : Sites S) : Interaction d where
  count := 0
  supp := fun _ => ∅
  term := fun _ => 0
  herm := fun _ => isHermitian_zero
  localTerm := fun i => Fin.elim0 i

theorem empty_energy (d : Sites S) : energy (emptyTerms d) = 0 := by
  simp [energy, emptyTerms]

def changeBasis (e : ι ≃ κ) : Channel ι κ where
  count := 1
  K := fun _ => (1 : Op ι).submatrix e.symm id
  tp := by
    simp only [Fin.sum_univ_one, conjTranspose_submatrix, conjTranspose_one,
      submatrix_mul_equiv, one_mul, submatrix_id_id]

theorem changeBasis_act (e : ι ≃ κ) (A : Op ι) :
    (changeBasis e).act A = A.submatrix e.symm e.symm := by
  change (∑ _j : Fin 1, (1 : Op ι).submatrix e.symm id * A *
    ((1 : Op ι).submatrix e.symm id)ᴴ) = _
  rw [Fin.sum_univ_one, conjTranspose_submatrix, conjTranspose_one]
  have h := submatrix_mul_equiv (1 : Op ι) A e.symm (Equiv.refl ι) id
  simp only [Equiv.coe_refl, one_mul, submatrix_id_id] at h
  rw [h]
  simpa using submatrix_mul_equiv A (1 : Op ι) e.symm (Equiv.refl ι) e.symm

theorem changeBasis_inverse (e : ι ≃ κ) :
    (changeBasis e.symm).act ∘ id ∘ (changeBasis e).act = id := by
  funext A
  ext i j
  simp [changeBasis_act]

theorem identity_bell (u : Fin 2 ≃ ι) : BellTest (1 : SuperC ι) 1 (1/2) := by
  refine ⟨changeBasis u,changeBasis u.symm,?_⟩
  change (2:ℝ)⁻¹ + 1/2 ≤
    (trace (bellQ 2 * extend ((changeBasis u.symm).act ∘ id ∘ (changeBasis u).act) (bellQ 2))).re
  rw [changeBasis_inverse]
  change _ ≤ (trace (bellQ 2 * bellQ 2)).re
  norm_num [bellQ, Matrix.trace, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]

theorem identity_dilation (ι : Type) [Fintype ι] [DecidableEq ι] :
    ∃ V : Matrix (ι × Unit) ι ℂ, IsDilation (1 : SuperC ι) V := by
  let u : ι × Unit ≃ ι := ⟨Prod.fst,fun i => (i,()),fun _ => rfl,fun _ => rfl⟩
  refine ⟨(1 : Op ι).submatrix u id,?_,?_⟩
  · rw [conjTranspose_submatrix,conjTranspose_one,submatrix_mul_equiv,Matrix.one_mul,submatrix_id_id]
  · intro X
    have he := changeBasis_act u.symm X
    change (∑ _ : Fin 1, (1 : Op ι).submatrix u id * X *
      ((1 : Op ι).submatrix u id)ᴴ) = X.submatrix u u at he
    rw [Fin.sum_univ_one] at he
    rw [he]
    ext i j
    simp [dropR,u]

end Barrier.Example


