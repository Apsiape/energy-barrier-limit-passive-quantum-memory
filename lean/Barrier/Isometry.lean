import Barrier.Entropy

noncomputable section
open Matrix TwoD
open scoped Classical ComplexOrder Kronecker
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B C R : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype R]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq R]

theorem H_trace {ρ : Op A} (h : ρ.IsHermitian) :
    H ρ = (trace (cfc Real.negMulLog ρ)).re := by
  rw [H_vN, Houghton.vN_eq h, Houghton.trace_cfc h, Complex.re_sum]
  simp only [Complex.ofReal_re, Real.negMulLog_eq_neg, Houghton.ent]

theorem H_relabel {ρ : Op A} (h : State ρ) (e : B ≃ A) :
    H (ρ.submatrix e e) = H ρ := by
  have hφ : Continuous (QIT.reindexHom e) :=
    LinearMap.continuous_of_finiteDimensional (QIT.reindexHom e).toLinearMap
  have hc : cfc Real.negMulLog (ρ.submatrix e e) = (cfc Real.negMulLog ρ).submatrix e e :=
    (StarAlgHom.map_cfc (QIT.reindexHom e) Real.negMulLog ρ
      Real.continuous_negMulLog.continuousOn hφ h.1.isHermitian (h.relabel e).1.isHermitian).symm
  rw [H_trace (h.relabel e).1.isHermitian, hc, QIT.trace_submatrix_equiv', H_trace h.1.isHermitian]

variable {V : Matrix B A ℂ}

theorem trace_iso (hv : Vᴴ * V = 1) (X : Op A) : trace (V * X * Vᴴ) = trace X := by
  rw [trace_mul_cycle, hv, Matrix.one_mul]

theorem State.iso {ρ : Op A} (h : State ρ) (hv : Vᴴ * V = 1) : State (V * ρ * Vᴴ) :=
  ⟨h.1.mul_mul_conjTranspose_same V, (trace_iso hv _).trans h.2⟩

def corner (hv : Vᴴ * V = 1) : Op A →⋆ₙₐ[ℂ] Op B where
  toFun X := V * X * Vᴴ
  map_zero' := by simp
  map_add' X Y := by simp only [Matrix.mul_add, Matrix.add_mul]
  map_mul' X Y := by
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ V, hv, Matrix.one_mul]
  map_smul' r X := by simp only [Matrix.mul_smul, Matrix.smul_mul, MonoidHom.id_apply]
  map_star' X := by simp only [star_eq_conjTranspose, conjTranspose_mul,
    conjTranspose_conjTranspose, Matrix.mul_assoc]

theorem H_iso (hv : Vᴴ * V = 1) {ρ : Op A} (h : State ρ) : H (V * ρ * Vᴴ) = H ρ := by
  have hφ : Continuous (corner hv) := by
    change Continuous (fun X : Op A => V * X * Vᴴ)
    fun_prop
  have hc := NonUnitalStarAlgHom.map_cfcₙ (corner hv) Real.negMulLog ρ
    Real.continuous_negMulLog.continuousOn Real.negMulLog_zero hφ
    h.1.isHermitian (h.iso hv).1.isHermitian
  simp only [cfcₙ_eq_cfc Real.continuous_negMulLog.continuousOn Real.negMulLog_zero] at hc
  change V * cfc Real.negMulLog ρ * Vᴴ = cfc Real.negMulLog (V * ρ * Vᴴ) at hc
  rw [H_trace (h.iso hv).1.isHermitian, ← hc, trace_iso hv, H_trace h.1.isHermitian]

def block (ρ : Op (R × A)) (i j : R) : Op A := Matrix.of fun a b => ρ (i,a) (j,b)

theorem extend_iso (V : Matrix B A ℂ) (ρ : Op (R × A)) :
    extend (fun X => V * X * Vᴴ) ρ =
      ((1 : Op R) ⊗ₖ V) * ρ * ((1 : Op R) ⊗ₖ V)ᴴ := by
  rw [conjTranspose_kronecker, conjTranspose_one]
  ext ⟨i,a⟩ ⟨j,b⟩
  simp [extend, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply,
    conjTranspose_apply, ite_mul, mul_ite]

theorem withReference (R : Type) [Fintype R] [DecidableEq R] (hv : Vᴴ * V = 1) :
    ((1 : Op R) ⊗ₖ V)ᴴ * ((1 : Op R) ⊗ₖ V) = 1 := by
  rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, hv, Matrix.one_mul,
    one_kronecker_one]

theorem State.extend_iso {ρ : Op (R × A)} (h : State ρ) (hv : Vᴴ * V = 1) :
    State (extend (fun X => V * X * Vᴴ) ρ) := by
  rw [Barrier.extend_iso]
  exact h.iso (withReference R hv)

theorem mi_iso (hv : Vᴴ * V = 1) {ρ : Op (R × A)} (h : State ρ) :
    mi (extend (fun X => V * X * Vᴴ) ρ) = mi ρ := by
  have hl : dropR (extend (fun X => V * X * Vᴴ) ρ) = dropR ρ := by
    ext i j
    exact trace_iso hv (block ρ i j)
  have hr : dropL (extend (fun X => V * X * Vᴴ) ρ) = V * dropL ρ * Vᴴ := by
    have hr' : dropL ρ = ∑ i, block ρ i i := by
      ext a b
      simp [dropL, block, Matrix.sum_apply]
    rw [hr', Matrix.mul_sum, Matrix.sum_mul]
    ext a b
    simp [dropL, extend, block, Matrix.sum_apply]
  rw [mi, hl, hr, H_iso hv h.right, extend_iso, H_iso (withReference R hv) h, mi]

theorem chain (ρ : Op (A × B × C)) : mi ρ - mi (leftTwo ρ) = cmi ρ := by
  have hl : dropR (leftTwo ρ) = dropR ρ := by
    ext a a'
    simp [dropR, leftTwo, Fintype.sum_prod_type]
  have hr : dropL (leftTwo ρ) = dropR (dropL ρ) := QIT.ptrL_margAB ρ
  unfold mi cmi
  rw [hl, hr]
  ring

theorem mi_drop {ρ : Op (A × B × C)} (h : State ρ) : mi (leftTwo ρ) ≤ mi ρ :=
  sub_nonneg.mp ((chain ρ).symm ▸ h.cmi_nonneg)

theorem mi_ends {ρ : Op (A × B × C)} (h : State ρ) : mi (ends ρ) ≤ mi ρ := by
  let e := Equiv.prodCongr (Equiv.refl A) (Equiv.prodComm C B)
  have hm := mi_drop (h.relabel e)
  have hr : dropR (ρ.submatrix e e) = dropR ρ := by
    ext a a'
    exact Fintype.sum_equiv (Equiv.prodComm C B) _ _ (fun _ => rfl)
  change mi (ends ρ) ≤ H (dropR (ρ.submatrix e e)) +
    H ((dropL ρ).submatrix (Equiv.prodComm C B) (Equiv.prodComm C B)) -
    H (ρ.submatrix e e) at hm
  rw [hr, H_relabel h.right, H_relabel h] at hm
  exact hm

theorem mi_difference_le {ρ : Op (A × B × C)} (h : State ρ) :
    mi (ends ρ) - mi (leftTwo ρ) ≤ cmi ρ := by
  rw [← chain]
  exact sub_le_sub (mi_ends h) le_rfl

end Barrier
