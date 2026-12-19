import FiniteLean.QIT.Monotonicity
import FiniteLean.QIT.Entropy.SSAUnconditional

/-!
# Strong subadditivity of von Neumann entropy (textbook form)

For every density matrix `ρ` on `A × B × C` (`= A × (B × C)`),
`S(ρ) + S(ρ_B) ≤ S(ρ_AB) + S(ρ_BC)` with `S = Houghton.vN`.

Route: `D(ρ ‖ 1/d_A ⊗ ρ_BC) = -S(ρ) + log d_A + S(ρ_BC)` (`relEnt_oneKron_eq`), monotonicity
of `relEnt` under tracing out `C` (`relEnt_ptrace_le`), then the affine path
`(1-ε) ρ + ε/D · 1` and continuity to pass from positive definite to all density matrices.
-/

set_option linter.unusedSectionVars false

namespace QIT

open Matrix
open scoped ComplexOrder Kronecker

section Reindex

variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- Reindexing along an equivalence as a star-algebra homomorphism. -/
noncomputable def reindexHom (e : m ≃ n) : Matrix n n ℂ →⋆ₐ[ℂ] Matrix m m ℂ where
  toFun M := M.submatrix e e
  map_one' := submatrix_one_equiv e
  map_mul' M N := (submatrix_mul_equiv M N e e e).symm
  map_zero' := by ext; simp
  map_add' M N := by ext; simp
  commutes' c := by
    ext i j
    simp [Algebra.algebraMap_eq_smul_one, one_apply, e.injective.eq_iff]
  map_star' M := by simp only [star_eq_conjTranspose, conjTranspose_submatrix]

theorem trace_submatrix_equiv' (M : Matrix n n ℂ) (e : m ≃ n) :
    (M.submatrix e e).trace = M.trace :=
  Fintype.sum_equiv e _ _ (fun _ => rfl)

theorem mlog_submatrix {M : Matrix n n ℂ} (hM : M.PosDef) (e : m ≃ n) :
    mlog (M.submatrix e e) = (mlog M).submatrix e e := by
  have hφ : Continuous (reindexHom e) :=
    LinearMap.continuous_of_finiteDimensional (reindexHom e).toLinearMap
  exact (StarAlgHom.map_cfc (reindexHom e) Real.log M (continuousOn_log_spectrum hM) hφ
    hM.isHermitian ((hM.isHermitian.isSelfAdjoint).map _)).symm

theorem relEnt_submatrix {ρ σ : Matrix n n ℂ} (hρ : ρ.PosDef) (hσ : σ.PosDef) (e : m ≃ n) :
    relEnt (ρ.submatrix e e) (σ.submatrix e e) = relEnt ρ σ := by
  rw [relEnt, relEnt, mlog_submatrix hρ, mlog_submatrix hσ,
    show (mlog ρ).submatrix e e - (mlog σ).submatrix e e = (mlog ρ - mlog σ).submatrix e e from
      (map_sub (reindexHom e) _ _).symm,
    submatrix_mul_equiv, trace_submatrix_equiv']

end Reindex

section Kron

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

/-- `B ↦ 1_X ⊗ₖ B` as a star-algebra homomorphism. -/
noncomputable def oneKron : Matrix Y Y ℂ →⋆ₐ[ℂ] Matrix (X × Y) (X × Y) ℂ where
  toFun B := (1 : Matrix X X ℂ) ⊗ₖ B
  map_one' := one_kronecker_one
  map_mul' A B := by
    show (1 : Matrix X X ℂ) ⊗ₖ (A * B) = (1 : Matrix X X ℂ) ⊗ₖ A * (1 : Matrix X X ℂ) ⊗ₖ B
    rw [← mul_kronecker_mul, Matrix.mul_one]
  map_zero' := kronecker_zero _
  map_add' A B := kronecker_add _ _ _
  commutes' c := by
    simp only [Algebra.algebraMap_eq_smul_one, kronecker_smul, one_kronecker_one]
  map_star' A := by
    simp only [star_eq_conjTranspose, conjTranspose_kronecker, conjTranspose_one]

theorem mlog_oneKron {B : Matrix Y Y ℂ} (hB : B.PosDef) :
    mlog ((1 : Matrix X X ℂ) ⊗ₖ B) = (1 : Matrix X X ℂ) ⊗ₖ mlog B := by
  have hφ : Continuous (oneKron (X := X) (Y := Y)) :=
    LinearMap.continuous_of_finiteDimensional (oneKron (X := X) (Y := Y)).toLinearMap
  exact (StarAlgHom.map_cfc (oneKron (X := X) (Y := Y)) Real.log B
    (continuousOn_log_spectrum hB) hφ hB.isHermitian ((hB.isHermitian.isSelfAdjoint).map _)).symm

/-- `D(ω ‖ 1/d_X ⊗ ω_Y) = -S(ω) + log d_X + S(ω_Y)` for positive definite `ω` of trace one. -/
theorem relEnt_oneKron_eq [Nonempty X] {ω : Matrix (X × Y) (X × Y) ℂ} (hω : ω.PosDef)
    (htr : ω.trace = 1) :
    relEnt ω ((Fintype.card X : ℝ)⁻¹ • ((1 : Matrix X X ℂ) ⊗ₖ ptrL ω)) =
      -Houghton.vN ω + Real.log (Fintype.card X) + Houghton.vN (ptrL ω) := by
  have hd : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  have hY : (ptrL ω).PosDef := ptrL_posDef hω
  have hK : ((1 : Matrix X X ℂ) ⊗ₖ ptrL ω).PosDef := PosDef.one.kronecker hY
  rw [Houghton.vN_eq_trace hω.isHermitian, Houghton.vN_eq_trace hY.isHermitian, relEnt,
    mlog_smul hK (inv_pos.2 hd), mlog_oneKron hY, Real.log_inv]
  have e1 : Houghton.qmlog ω = mlog ω := rfl
  have e2 : Houghton.qmlog (ptrL ω) = mlog (ptrL ω) := rfl
  rw [e1, e2, Matrix.mul_sub, Matrix.mul_add, trace_sub, trace_add, Matrix.mul_smul,
    Matrix.mul_one, trace_smul, trace_mul_one_kronecker, htr]
  simp only [Complex.sub_re, Complex.add_re, Complex.real_smul]
  simp [Complex.log_re]
  ring

end Kron

section SSA

variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C] [DecidableEq A] [DecidableEq B]
  [DecidableEq C]

/-- The `A × B` marginal `ρ_AB = Tr_C ρ` of a matrix on `A × B × C = A × (B × C)`. -/
def margAB (ρ : Matrix (A × B × C) (A × B × C) ℂ) : Matrix (A × B) (A × B) ℂ :=
  ptrR (ρ.submatrix (Equiv.prodAssoc A B C) (Equiv.prodAssoc A B C))

theorem ptrL_margAB (ρ : Matrix (A × B × C) (A × B × C) ℂ) :
    ptrL (margAB ρ) = ptrR (ptrL ρ) := by
  ext b b'
  simp only [margAB, ptrL, ptrR, of_apply, submatrix_apply, Equiv.prodAssoc_apply]
  exact Finset.sum_comm

theorem margAB_oneKron (M : Matrix (B × C) (B × C) ℂ) :
    margAB ((1 : Matrix A A ℂ) ⊗ₖ M) = (1 : Matrix A A ℂ) ⊗ₖ ptrR M := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp [margAB, ptrR, kronecker_apply, Finset.mul_sum]

theorem margAB_rsmul (c : ℝ) (M : Matrix (A × B × C) (A × B × C) ℂ) :
    margAB (c • M) = c • margAB M := by
  rw [margAB, margAB, show (c • M).submatrix (Equiv.prodAssoc A B C) (Equiv.prodAssoc A B C) =
    c • M.submatrix (Equiv.prodAssoc A B C) (Equiv.prodAssoc A B C) from rfl, ptrR_rsmul]

/-- SSA for positive definite states of trace one. -/
theorem ssa_posDef [Nonempty A] [Nonempty C] {ρ : Matrix (A × B × C) (A × B × C) ℂ} (hρ : ρ.PosDef)
    (htr : ρ.trace = 1) :
    Houghton.vN ρ + Houghton.vN (ptrR (ptrL ρ)) ≤
      Houghton.vN (margAB ρ) + Houghton.vN (ptrL ρ) := by
  set e := Equiv.prodAssoc A B C
  have hρ' : (ρ.submatrix e e).PosDef := hρ.submatrix e.injective
  set τ := (Fintype.card A : ℝ)⁻¹ • ((1 : Matrix A A ℂ) ⊗ₖ ptrL ρ) with hτdef
  have hd : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have hτ : τ.PosDef := (PosDef.one.kronecker (ptrL_posDef hρ)).smul (inv_pos.2 hd)
  have hmono := relEnt_ptrace_le hρ' (hτ.submatrix e.injective)
  rw [relEnt_submatrix hρ hτ e] at hmono
  have h1 : ptrR (τ.submatrix e e) =
      (Fintype.card A : ℝ)⁻¹ • ((1 : Matrix A A ℂ) ⊗ₖ ptrL (margAB ρ)) := by
    rw [ptrL_margAB, ← margAB_oneKron, ← margAB_rsmul]
    rfl
  have htr' : (margAB ρ).trace = 1 := by
    rw [margAB, trace_ptrR, trace_submatrix_equiv', htr]
  change relEnt (margAB ρ) _ ≤ _ at hmono
  have h2 : relEnt ρ τ = _ := relEnt_oneKron_eq hρ htr
  rw [h1, relEnt_oneKron_eq (ω := margAB ρ) (ptrR_posDef hρ') htr', h2, ptrL_margAB] at hmono
  linarith

end SSA

section Path

/-- The affine path `(1-ε) M + (ε/d) 1`. -/
noncomputable def path {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ) (ε d : ℝ) :
    Matrix n n ℂ := ((1 - ε : ℝ) : ℂ) • M + ((ε / d : ℝ) : ℂ) • (1 : Matrix n n ℂ)

section PT
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

theorem ptrL_path [Nonempty X] (M : Matrix (X × Y) (X × Y) ℂ) (ε d : ℝ) :
    ptrL (path M ε (Fintype.card X * d)) = path (ptrL M) ε d := by
  have hX : (Fintype.card X : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  ext y y'
  simp only [path, ptrL, of_apply, Matrix.add_apply, Matrix.smul_apply, Finset.sum_add_distrib,
    ← Finset.smul_sum, one_apply, Prod.mk.injEq, true_and, smul_eq_mul]
  by_cases h : y = y' <;> simp [h, Finset.mul_sum] <;> push_cast <;> field_simp

theorem ptrR_path [Nonempty Y] (M : Matrix (X × Y) (X × Y) ℂ) (ε d : ℝ) :
    ptrR (path M ε (d * Fintype.card Y)) = path (ptrR M) ε d := by
  have hY : (Fintype.card Y : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  ext x x'
  simp only [path, ptrR, of_apply, Matrix.add_apply, Matrix.smul_apply, Finset.sum_add_distrib,
    ← Finset.smul_sum, one_apply, Prod.mk.injEq, and_true, smul_eq_mul]
  by_cases h : x = x' <;> simp [h, Finset.mul_sum] <;> push_cast <;> field_simp

theorem trace_path {n : Type} [Fintype n] [DecidableEq n] {M : Matrix n n ℂ} (h : M.trace = 1)
    (ε : ℝ) (hn : (Fintype.card n : ℝ) ≠ 0) : (path M ε (Fintype.card n)).trace = 1 := by
  rw [path, trace_add, trace_smul, trace_smul, h, trace_one]
  simp only [smul_eq_mul]
  have hn' : (Fintype.card n : ℂ) ≠ 0 := by exact_mod_cast hn
  push_cast
  field_simp
  ring

theorem path_zero {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ) (d : ℝ) :
    path M 0 d = M := by simp [path]
end PT

theorem posSemidef_of_isDensity {n : Type} [Fintype n] [DecidableEq n] {ρ : Matrix n n ℂ}
    (h : Houghton.IsDensity ρ) : ρ.PosSemidef := by
  refine posSemidef_iff_dotProduct_mulVec.2 ⟨h.1, fun x => ?_⟩
  rw [Complex.nonneg_iff]
  exact ⟨h.2.1 x, by simpa using (h.1.im_star_dotProduct_mulVec_self x).symm⟩

theorem path_posDef {n : Type} [Fintype n] [DecidableEq n] {M : Matrix n n ℂ}
    (hM : M.PosSemidef) {ε d : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hd : 0 < d) :
    (path M ε d).PosDef := by
  rw [path, add_comm]
  exact (PosDef.one.smul (Complex.zero_lt_real.2 (div_pos hε0 hd))).add_posSemidef
    (hM.smul (Complex.zero_le_real.2 (sub_nonneg.2 hε1)))

section SSAFull
variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C] [DecidableEq A] [DecidableEq B]
  [DecidableEq C]

theorem margAB_path [Nonempty C] (M : Matrix (A × B × C) (A × B × C) ℂ) (ε : ℝ) :
    margAB (path M ε (Fintype.card A * (Fintype.card B * Fintype.card C))) =
      path (margAB M) ε (Fintype.card A * Fintype.card B) := by
  have h : (path M ε (Fintype.card A * (Fintype.card B * Fintype.card C))).submatrix
      (Equiv.prodAssoc A B C) (Equiv.prodAssoc A B C) =
      path (M.submatrix (Equiv.prodAssoc A B C) (Equiv.prodAssoc A B C)) ε
        (Fintype.card A * Fintype.card B * Fintype.card C) := by
    ext ⟨⟨a, b⟩, c⟩ ⟨⟨a', b'⟩, c'⟩
    simp [path, one_apply, Prod.ext_iff, mul_assoc, and_assoc]
  rw [margAB, h, ptrR_path]
  rfl


/-- **Strong subadditivity of von Neumann entropy** (Lieb–Ruskai), textbook form.
For every density matrix `ρ` on `A × B × C` (`Houghton.IsDensity`: Hermitian, positive
semidefinite, trace one), with `ρ_BC = Tr_A ρ = ptrL ρ`, `ρ_B = Tr_C ρ_BC = ptrR (ptrL ρ)`,
`ρ_AB = Tr_C ρ = margAB ρ`, and `S = Houghton.vN`:
`S(ρ) + S(ρ_B) ≤ S(ρ_AB) + S(ρ_BC)`. -/
theorem strongSubadditivity {ρ : Matrix (A × B × C) (A × B × C) ℂ}
    (hρ : Houghton.IsDensity ρ) :
    Houghton.vN ρ + Houghton.vN (ptrR (ptrL ρ)) ≤
      Houghton.vN (margAB ρ) + Houghton.vN (ptrL ρ) := by
  have hne : Nonempty (A × B × C) := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := hρ.2.2
    simp [Matrix.trace] at this
  obtain ⟨⟨a, b, c⟩⟩ := hne
  have : Nonempty A := ⟨a⟩
  have : Nonempty B := ⟨b⟩
  have : Nonempty C := ⟨c⟩
  have hPSD := posSemidef_of_isDensity hρ
  have h1 : (ptrL ρ).PosSemidef := by rw [ptrL_eq]; exact ptrR_posSemidef (hPSD.submatrix _)
  have h2 : (ptrR (ptrL ρ)).PosSemidef := ptrR_posSemidef h1
  have h3 : (margAB ρ).PosSemidef := ptrR_posSemidef (hPSD.submatrix _)
  have hA : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have hB : (0 : ℝ) < Fintype.card B := by exact_mod_cast Fintype.card_pos
  have hC : (0 : ℝ) < Fintype.card C := by exact_mod_cast Fintype.card_pos
  set dA : ℝ := (Fintype.card A : ℝ) with hdA
  set dB : ℝ := (Fintype.card B : ℝ) with hdB
  set dC : ℝ := (Fintype.card C : ℝ) with hdC
  let f : ℝ → ℝ := fun ε =>
    (∑ i, Houghton.ent ((1 - ε) * hρ.1.eigenvalues i + ε / (dA * (dB * dC)))) +
    (∑ i, Houghton.ent ((1 - ε) * h2.1.eigenvalues i + ε / dB)) -
    (∑ i, Houghton.ent ((1 - ε) * h3.1.eigenvalues i + ε / (dA * dB))) -
    (∑ i, Houghton.ent ((1 - ε) * h1.1.eigenvalues i + ε / (dB * dC)))
  have hcont : Continuous f :=
    (((Houghton.continuous_vN_path hρ.1 _).add (Houghton.continuous_vN_path h2.1 _)).sub
      (Houghton.continuous_vN_path h3.1 _)).sub (Houghton.continuous_vN_path h1.1 _)
  have hval : ∀ ε, f ε = Houghton.vN (path ρ ε (dA * (dB * dC))) +
      Houghton.vN (path (ptrR (ptrL ρ)) ε dB) - Houghton.vN (path (margAB ρ) ε (dA * dB)) -
      Houghton.vN (path (ptrL ρ) ε (dB * dC)) := by
    intro ε
    simp only [path, Houghton.vN_path hρ.1, Houghton.vN_path h1.1, Houghton.vN_path h2.1,
      Houghton.vN_path h3.1, f]
  have hle : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, f ε ≤ 0 := by
    intro ε hε
    have hD : (Fintype.card (A × B × C) : ℝ) = dA * (dB * dC) := by
      simp [Fintype.card_prod, dA, dB, dC]
    have hPD : (path ρ ε (dA * (dB * dC))).PosDef :=
      path_posDef hPSD hε.1 hε.2.le (by positivity)
    have htr : (path ρ ε (dA * (dB * dC))).trace = 1 := by
      rw [← hD]; exact trace_path hρ.2.2 ε (by rw [hD]; positivity)
    have hs := ssa_posDef hPD htr
    rw [ptrL_path, ptrR_path, margAB_path] at hs
    rw [hval]
    linarith
  have h0 : f 0 ≤ 0 :=
    le_of_tendsto ((hcont.tendsto 0).mono_left nhdsWithin_le_nhds)
      (Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) hle)
  rw [hval, path_zero, path_zero, path_zero, path_zero] at h0
  linarith

end SSAFull
end Path

end QIT
