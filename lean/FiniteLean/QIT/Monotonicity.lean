import FiniteLean.QIT.PartialTrace
import FiniteLean.QIT.RelEntConvex
import FiniteLean.QIT.Integral

/-!
# Monotonicity of relative entropy under partial trace

Ingredients:
* `relEnt_convexOn`: joint convexity packaged as `ConvexOn` on pairs of positive definite
  matrices (from `relEnt_jointlyConvex_of integralRep`);
* `relEnt_mixedUnitary_le`: Jensen + unitary invariance give monotonicity under uniform
  mixed-unitary channels;
* `mlog_kronOne`, `mlog_smul`, `relEnt_smul_kronOne`: additivity of `relEnt` under `⊗ₖ 1/d`;
* `twirl_eq`: the uniform average over `(σ, s) : Perm Y × (Y → Bool)` of conjugation by the
  local signed permutation unitary `1 ⊗ spm (σ, s)` is `M ↦ Tr_Y M ⊗ 1/d`;
* `relEnt_ptrace_le`: `D(Tr_Y ρ ‖ Tr_Y σ) ≤ D(ρ ‖ σ)` for positive definite `ρ, σ`.
-/

set_option linter.unusedSectionVars false

namespace QIT

open Matrix
open scoped ComplexOrder Kronecker

section General

variable {n : Type} [Fintype n] [DecidableEq n]

/-- Joint convexity of `relEnt`, packaged as `ConvexOn` on pairs of positive definite matrices. -/
theorem relEnt_convexOn :
    ConvexOn ℝ {p : Matrix n n ℂ × Matrix n n ℂ | p.1.PosDef ∧ p.2.PosDef}
      (fun p => relEnt p.1 p.2) := by
  refine ⟨?_, ?_⟩
  · intro x hx y hy a b ha hb hab
    obtain rfl : b = 1 - a := by linarith
    exact ⟨PosDef.convexComb hx.1 hy.1 ha (by linarith),
      PosDef.convexComb hx.2 hy.2 ha (by linarith)⟩
  · intro x hx y hy a b ha hb hab
    obtain rfl : b = 1 - a := by linarith
    simpa [smul_eq_mul] using
      relEnt_jointlyConvex_of integralRep hx.1 hy.1 hx.2 hy.2 ha (by linarith)

theorem posDef_unitary_conj (U : Matrix.unitaryGroup n ℂ) {ρ : Matrix n n ℂ} (hρ : ρ.PosDef) :
    ((U : Matrix n n ℂ) * ρ * star (U : Matrix n n ℂ)).PosDef :=
  (Matrix.IsUnit.posDef_star_right_conjugate_iff
    Unitary.isUnit_coe).2 hρ

/-- Monotonicity of relative entropy under a uniform mixed-unitary channel. -/
theorem relEnt_mixedUnitary_le {ι : Type} (s : Finset ι) (hs : s.Nonempty)
    (U : ι → Matrix.unitaryGroup n ℂ) {ρ σ : Matrix n n ℂ} (hρ : ρ.PosDef) (hσ : σ.PosDef) :
    relEnt (∑ i ∈ s, (s.card : ℝ)⁻¹ • ((U i : Matrix n n ℂ) * ρ * star (U i : Matrix n n ℂ)))
      (∑ i ∈ s, (s.card : ℝ)⁻¹ • ((U i : Matrix n n ℂ) * σ * star (U i : Matrix n n ℂ))) ≤
      relEnt ρ σ := by
  have hc : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  have h := (relEnt_convexOn (n := n)).map_sum_le (t := s) (w := fun _ => (s.card : ℝ)⁻¹)
    (p := fun i => ((U i : Matrix n n ℂ) * ρ * star (U i : Matrix n n ℂ),
      (U i : Matrix n n ℂ) * σ * star (U i : Matrix n n ℂ)))
    (fun _ _ => by positivity)
    (by rw [Finset.sum_const, nsmul_eq_mul]; field_simp)
    (fun i _ => ⟨posDef_unitary_conj _ hρ, posDef_unitary_conj _ hσ⟩)
  simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd,
    relEnt_unitary_conj _ hρ hσ, Finset.sum_const, smul_eq_mul, nsmul_eq_mul] at h
  refine h.trans (le_of_eq ?_)
  field_simp

/-- `log (r • A) = log r • 1 + log A` for `r > 0` and `A` positive definite. -/
theorem mlog_smul {A : Matrix n n ℂ} (hA : A.PosDef) {r : ℝ} (hr : 0 < r) :
    mlog (r • A) = Real.log r • (1 : Matrix n n ℂ) + mlog A := by
  have hsa : IsSelfAdjoint A := hA.isHermitian
  have hne : ∀ z ∈ spectrum ℝ A, z ≠ 0 := fun z hz h0 =>
    (spectrum.zero_notMem_iff ℝ).2 hA.isUnit (h0 ▸ hz)
  have hcont : ContinuousOn Real.log ((r • ·) '' spectrum ℝ A) := by
    refine Real.continuousOn_log.mono ?_
    rintro _ ⟨z, hz, rfl⟩
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff, smul_eq_mul]
    exact mul_ne_zero hr.ne' (hne z hz)
  rw [mlog, ← cfc_comp_smul r Real.log A hcont hsa, mlog]
  calc cfc (fun x => Real.log (r • x)) A = cfc (fun z => Real.log r + Real.log z) A :=
        cfc_congr fun z hz => by rw [smul_eq_mul, Real.log_mul hr.ne' (hne z hz)]
    _ = _ := by
        rw [cfc_const_add _ _ _ (continuousOn_log_spectrum hA) hsa,
          Algebra.algebraMap_eq_smul_one]

end General

section Kron

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

/-- `A ↦ A ⊗ₖ 1_Y` as a star-algebra homomorphism. -/
noncomputable def kronOne : Matrix X X ℂ →⋆ₐ[ℂ] Matrix (X × Y) (X × Y) ℂ where
  toFun A := A ⊗ₖ (1 : Matrix Y Y ℂ)
  map_one' := one_kronecker_one
  map_mul' A B := by
    show (A * B) ⊗ₖ (1 : Matrix Y Y ℂ) = A ⊗ₖ (1 : Matrix Y Y ℂ) * B ⊗ₖ (1 : Matrix Y Y ℂ)
    rw [← mul_kronecker_mul, Matrix.mul_one]
  map_zero' := zero_kronecker _
  map_add' A B := add_kronecker _ _ _
  commutes' c := by
    simp only [Algebra.algebraMap_eq_smul_one, smul_kronecker, one_kronecker_one]
  map_star' A := by
    simp only [star_eq_conjTranspose, conjTranspose_kronecker, conjTranspose_one]

theorem mlog_kronOne {A : Matrix X X ℂ} (hA : A.PosDef) :
    mlog (A ⊗ₖ (1 : Matrix Y Y ℂ)) = mlog A ⊗ₖ (1 : Matrix Y Y ℂ) := by
  have hφ : Continuous (kronOne (X := X) (Y := Y)) :=
    LinearMap.continuous_of_finiteDimensional (kronOne (X := X) (Y := Y)).toLinearMap
  have h := StarAlgHom.map_cfc (kronOne (X := X) (Y := Y)) Real.log A
    (continuousOn_log_spectrum hA) hφ hA.isHermitian ((hA.isHermitian.isSelfAdjoint).map _)
  exact h.symm

/-- Additivity: `D(ρ ⊗ 1/d ‖ σ ⊗ 1/d) = D(ρ ‖ σ)`. -/
theorem relEnt_smul_kronOne [Nonempty Y] {A B : Matrix X X ℂ} (hA : A.PosDef)
    (hB : B.PosDef) :
    relEnt ((Fintype.card Y : ℝ)⁻¹ • (A ⊗ₖ (1 : Matrix Y Y ℂ)))
      ((Fintype.card Y : ℝ)⁻¹ • (B ⊗ₖ (1 : Matrix Y Y ℂ))) = relEnt A B := by
  have hd : (0 : ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  have hc : 0 < (Fintype.card Y : ℝ)⁻¹ := inv_pos.2 hd
  have hA' : (A ⊗ₖ (1 : Matrix Y Y ℂ)).PosDef := hA.kronecker PosDef.one
  have hB' : (B ⊗ₖ (1 : Matrix Y Y ℂ)).PosDef := hB.kronecker PosDef.one
  rw [relEnt, relEnt, mlog_smul hA' hc, mlog_smul hB' hc, mlog_kronOne hA, mlog_kronOne hB,
    add_sub_add_left_eq_sub,
    show mlog A ⊗ₖ (1 : Matrix Y Y ℂ) - mlog B ⊗ₖ (1 : Matrix Y Y ℂ) =
      (mlog A - mlog B) ⊗ₖ (1 : Matrix Y Y ℂ) from (map_sub (kronOne (X := X) (Y := Y)) _ _).symm,
    Matrix.smul_mul, ← mul_kronecker_mul,
    Matrix.mul_one, trace_smul, trace_kronecker, trace_one]
  rw [Complex.real_smul, ← mul_assoc, mul_comm, ← mul_assoc]
  have : (Fintype.card Y : ℂ) * (((Fintype.card Y : ℝ)⁻¹ : ℝ) : ℂ) = 1 := by
    rw [Complex.ofReal_inv, Complex.ofReal_natCast]
    exact mul_inv_cancel₀ (by exact_mod_cast hd.ne')
  rw [this, one_mul]

/-- `±1` attached to a Boolean. -/
def sgnB (b : Bool) : ℂ := if b then -1 else 1

theorem sgnB_mul_self (b : Bool) : sgnB b * sgnB b = 1 := by cases b <;> simp [sgnB]

theorem star_sgnB (b : Bool) : star (sgnB b) = sgnB b := by cases b <;> simp [sgnB]

/-- The signed permutation matrix `e_w ↦ ± e_{σ w}` attached to `g = (σ, s)`. -/
def spm (g : Equiv.Perm Y × (Y → Bool)) : Matrix Y Y ℂ :=
  Matrix.of fun z w => if g.1.symm z = w then sgnB (g.2 w) else 0

theorem spm_mul_star (g : Equiv.Perm Y × (Y → Bool)) : spm g * star (spm g) = 1 := by
  ext z z'
  simp only [spm, mul_apply, star_eq_conjTranspose, conjTranspose_apply, of_apply, one_apply,
    apply_ite (star : ℂ → ℂ), star_zero, star_sgnB, ite_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
  by_cases h : z = z'
  · subst h; simp [sgnB_mul_self]
  · simp [h]

theorem conj_apply (g : Equiv.Perm Y × (Y → Bool)) (M : Matrix (X × Y) (X × Y) ℂ)
    (x x' : X) (y y' : Y) :
    (((1 : Matrix X X ℂ) ⊗ₖ spm g) * M * star ((1 : Matrix X X ℂ) ⊗ₖ spm g)) (x, y) (x', y') =
      sgnB (g.2 (g.1.symm y)) * sgnB (g.2 (g.1.symm y')) * M (x, g.1.symm y) (x', g.1.symm y') := by
  simp only [mul_apply, star_eq_conjTranspose, conjTranspose_apply, kronecker_apply, one_apply,
    spm, of_apply, Fintype.sum_prod_type, apply_ite (star : ℂ → ℂ), star_zero, star_one,
    star_mul', star_sgnB, ite_mul, mul_ite, zero_mul, mul_zero, one_mul, mul_one,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_mul]
  ring

theorem sum_sgnB (a b : Y) (c : ℂ) :
    ∑ s : Y → Bool, sgnB (s a) * sgnB (s b) * c =
      if a = b then (Fintype.card (Y → Bool) : ℂ) * c else 0 := by
  split_ifs with h
  · subst h; simp [sgnB_mul_self]
  · let e : (Y → Bool) ≃ (Y → Bool) :=
      (Function.Involutive.toPerm (fun s z => if z = a then !s z else s z) (by
        intro s; funext z; by_cases hz : z = a <;> simp [hz]))
    have h2 := Equiv.sum_comp e (fun s => sgnB (s a) * sgnB (s b) * c)
    have hflip : ∀ s : Y → Bool, sgnB ((e s) a) * sgnB ((e s) b) * c =
        -(sgnB (s a) * sgnB (s b) * c) := by
      intro s
      have he : ∀ z, e s z = if z = a then !s z else s z := fun _ => rfl
      rw [he, he, if_pos rfl, if_neg (Ne.symm h)]
      cases s a <;> cases s b <;> simp [sgnB]
    simp only [hflip, Finset.sum_neg_distrib] at h2
    linear_combination -h2 / 2

theorem sum_perm_symm (f : Y → ℂ) (y : Y) :
    (Fintype.card Y : ℂ) * ∑ σ : Equiv.Perm Y, f (σ.symm y) =
      (Fintype.card (Equiv.Perm Y) : ℂ) * ∑ z, f z := by
  have key : ∀ y'', ∑ σ : Equiv.Perm Y, f (σ.symm y) = ∑ σ : Equiv.Perm Y, f (σ.symm y'') := by
    intro y''
    rw [← Equiv.sum_comp (Equiv.mulLeft (Equiv.swap y y''))]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp [Equiv.Perm.mul_def, Equiv.swap_apply_left, Equiv.symm_swap]
  calc (Fintype.card Y : ℂ) * ∑ σ : Equiv.Perm Y, f (σ.symm y)
      = ∑ y'' : Y, ∑ σ : Equiv.Perm Y, f (σ.symm y'') := by
        rw [← Finset.sum_congr rfl fun y'' _ => key y'', Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul]
    _ = ∑ σ : Equiv.Perm Y, ∑ z, f z := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun σ _ => Equiv.sum_comp σ.symm f
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- The local unitary `1 ⊗ spm g`. -/
noncomputable def locU (g : Equiv.Perm Y × (Y → Bool)) : Matrix.unitaryGroup (X × Y) ℂ :=
  ⟨(1 : Matrix X X ℂ) ⊗ₖ spm g, by
    rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_kronecker,
      conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul, ← star_eq_conjTranspose,
      spm_mul_star, one_kronecker_one]⟩

/-- The uniform average of the local signed-permutation conjugations is the depolarizer
`M ↦ Tr_Y M ⊗ 1/d`. -/
theorem twirl_eq [Nonempty Y] (M : Matrix (X × Y) (X × Y) ℂ) :
    ∑ g : Equiv.Perm Y × (Y → Bool),
      ((Finset.univ : Finset (Equiv.Perm Y × (Y → Bool))).card : ℝ)⁻¹ •
        ((locU (X := X) g : Matrix (X × Y) (X × Y) ℂ) * M *
          star (locU (X := X) g : Matrix (X × Y) (X × Y) ℂ)) =
    (Fintype.card Y : ℝ)⁻¹ • (ptrR M ⊗ₖ (1 : Matrix Y Y ℂ)) := by
  ext ⟨x, y⟩ ⟨x', y'⟩
  have hd : (Fintype.card Y : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [Matrix.sum_apply, Matrix.smul_apply, locU, conj_apply, kronecker_apply, one_apply,
    Fintype.sum_prod_type, sum_sgnB, ptrR, of_apply, Complex.real_smul, ← Finset.mul_sum,
    Finset.card_univ, Fintype.card_prod, EmbeddingLike.apply_eq_iff_eq]
  by_cases h : y = y'
  · subst h
    simp only [if_true, mul_one]
    rw [← Finset.mul_sum]
    have hP := sum_perm_symm (fun z => M (x, z) (x', z)) y
    have hB : (Fintype.card (Y → Bool) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have hPn : (Fintype.card (Equiv.Perm Y) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    push_cast
    field_simp
    linear_combination hP
  · simp [h]

/-- **Monotonicity of the Umegaki relative entropy under partial trace.**
For positive definite `ρ σ` on `X × Y` (not necessarily normalized),
`D(Tr_Y ρ ‖ Tr_Y σ) ≤ D(ρ ‖ σ)`, where `D ρ σ = Re Tr (ρ (log ρ - log σ))` is `QIT.relEnt`
and `Tr_Y` is `QIT.ptrR`. Proof: joint convexity (Jensen) plus unitary invariance give
monotonicity under the signed-permutation twirl, which equals `M ↦ Tr_Y M ⊗ 1/d`
(`twirl_eq`); then additivity `relEnt_smul_kronOne`. -/
theorem relEnt_ptrace_le {ρ σ : Matrix (X × Y) (X × Y) ℂ} (hρ : ρ.PosDef) (hσ : σ.PosDef) :
    relEnt (ptrR ρ) (ptrR σ) ≤ relEnt ρ σ := by
  cases isEmpty_or_nonempty Y with
  | inl hY =>
    have : IsEmpty (X × Y) := inferInstance
    have h1 : ∀ M : Matrix (X × Y) (X × Y) ℂ, ptrR M = 0 := fun M => by
      ext x x'; simp [ptrR]
    rw [h1, h1, relEnt, relEnt]
    simp [Matrix.trace, Fintype.sum_empty]
  | inr hY =>
    rw [← relEnt_smul_kronOne (Y := Y) (ptrR_posDef hρ) (ptrR_posDef hσ), ← twirl_eq, ← twirl_eq]
    exact relEnt_mixedUnitary_le Finset.univ Finset.univ_nonempty (fun g => locU g) hρ hσ

end Kron

end QIT
