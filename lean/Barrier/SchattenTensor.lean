import Barrier.Ideal

noncomputable section
open Matrix TwoD Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]


open SquareTrace
namespace Schatten
variable {p q : ℝ} {X Y : Op A}


theorem kron_le (X : Op A) (Y : Op B) : ‖X ⊗ₖ Y‖ ≤ ‖X‖ * ‖Y‖ := by
  have ht : X ⊗ₖ Y = (X ⊗ₖ (1 : Op B)) * ((1 : Op A) ⊗ₖ Y) := by
    rw [← mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul]
  rw [ht]
  apply (norm_mul_le _ _).trans
  have hx : ‖X ⊗ₖ (1 : Op B)‖ ≤ ‖X‖ :=
    NonUnitalStarAlgHom.norm_apply_le (QIT.kronOne : Op A →⋆ₐ[ℂ] Op (A × B)) X
  have hy : ‖(1 : Op A) ⊗ₖ Y‖ ≤ ‖Y‖ :=
    NonUnitalStarAlgHom.norm_apply_le (QIT.oneKron : Op B →⋆ₐ[ℂ] Op (A × B)) Y
  exact mul_le_mul hx hy (norm_nonneg _) (norm_nonneg _)

theorem kron_contraction {X : Op A} {Y : Op B} (hx : ‖X‖ ≤ 1) (hy : ‖Y‖ ≤ 1) :
    ‖X ⊗ₖ Y‖ ≤ 1 :=
  (kron_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hy).trans hx)

theorem Atom.tensor {Y : Op B} (hx : Atom p X) (hy : Atom p Y) :
    Atom p (X ⊗ₖ Y) := by
  obtain ⟨U,V,a,hu,hv,ha,hs,rfl⟩ := hx
  obtain ⟨W,Z,b,hw,hz,hb,ht,rfl⟩ := hy
  refine ⟨U ⊗ₖ W,V ⊗ₖ Z,fun i => a i.1*b i.2,kron_contraction hu hw,kron_contraction hv hz,
    fun _ => mul_nonneg (ha _) (hb _),?_,?_⟩
  · rw [Fintype.sum_prod_type]
    simp only [Real.mul_rpow (ha _) (hb _),← Finset.mul_sum,← Finset.sum_mul]
    exact (mul_le_of_le_one_right (Finset.sum_nonneg fun i _ =>
      Real.rpow_nonneg (ha i) p) ht).trans hs
  · simp only [mul_kronecker_mul,realDiag,diagonal_kronecker_diagonal,Complex.ofReal_mul]

theorem sn_tensor (hp : 1 < p) (X : Op A) (Y : Op B) :
    sn p (X ⊗ₖ Y) = sn p X * sn p Y := by
  have hpq := Real.HolderConjugate.conjExponent hp
  apply le_antisymm
  · obtain ⟨U,hu,hx⟩ := normalize hpq.pos X
    obtain ⟨V,hv,hy⟩ := normalize hpq.pos Y
    conv_lhs => rw [hx,hy,smul_kronecker,kronecker_smul,smul_smul,sn_smul hp,
      abs_of_nonneg (mul_nonneg (nonneg _ _) (nonneg _ _))]
    exact mul_le_of_le_one_right (mul_nonneg (nonneg _ _) (nonneg _ _))
      (atom_bound hp (hu.tensor hv))
  · obtain ⟨U,hu,hx⟩ := norm_witness hpq X
    obtain ⟨V,hv,hy⟩ := norm_witness hpq Y
    have hh := trace_atom hpq (X ⊗ₖ Y) (hu.tensor hv)
    rwa [← mul_kronecker_mul,trace_kronecker,norm_mul,hx,hy] at hh

/-- Contraction of the second tensor factor against a dual matrix. -/
def contract (X : Op (A × B)) (Y : Op B) : Op A :=
  dropR (X * ((1 : Op A) ⊗ₖ Y))

theorem contract_trace (X : Op (A × B)) (Y : Op B) (Z : Op A) :
    trace (contract X Y * Z) = trace (X * (Z ⊗ₖ Y)) := by
  change trace (QIT.ptrR (X * ((1 : Op A) ⊗ₖ Y)) * Z) = _
  rw [← QIT.trace_mul_kronecker_one,Matrix.mul_assoc,← mul_kronecker_mul,
    Matrix.one_mul,Matrix.mul_one]

theorem contract_bound (hpq : p.HolderConjugate q) (X : Op (A × B)) (Y : Op B) :
    sn p (contract X Y) ≤ sn p X * sn q Y := by
  obtain ⟨Z,hz,he⟩ := (dual hpq (contract X Y)).1
  rw [he,contract_trace]
  apply (trace_holder hpq _ _).trans
  rw [sn_tensor hpq.symm.lt]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (nonneg _ _) hz) (nonneg _ _)

end Schatten
end Barrier

