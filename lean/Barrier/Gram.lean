import Barrier.Minimum
import Mathlib.Data.Matrix.ColumnRowPartitioned

noncomputable section
open Matrix TwoD
open scoped Classical ComplexOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B E I : Type} [Fintype A] [Fintype B] [Fintype E] [Fintype I]
  [DecidableEq A] [DecidableEq B] [DecidableEq E] [DecidableEq I]

/-- Finite spectral inversion on the support. No positive lower bound is required. -/
theorem inner_inverse {X : Op A} (h : X.IsHermitian) :
    ∃ J : Op A, J.IsHermitian ∧ X * J * X = X := by
  let f : ℝ → ℝ := fun t => t⁻¹
  have hc (g : ℝ → ℝ) : ContinuousOn g (spectrum ℝ X) :=
    (Matrix.finite_real_spectrum (A := X)).continuousOn g
  have he : cfc (fun t : ℝ => id t * f t * id t) X = cfc (id : ℝ → ℝ) X := by
    have hfun : (fun t : ℝ => id t * f t * id t) = id := by
      ext t
      exact mul_inv_mul_cancel t
    rw [hfun]
  refine ⟨cfc f X,(cfc_predicate f X : IsSelfAdjoint (cfc f X)),?_⟩
  rw [cfc_mul (fun t => id t * f t) id X (hc _) (hc _),
    cfc_mul id f X (hc _) (hc _), cfc_id ℝ X h.isSelfAdjoint] at he
  exact he

theorem support_identity {X J : Op A} (h : X * J * X = X)
    {V : Matrix A E ℂ} (hv : V * Vᴴ = X) : X * J * V = V := by
  have he : (X*J - 1) * V = 0 := by
    apply trace_mul_conjTranspose_self_eq_zero_iff.mp
    rw [conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc (X*J - 1), hv,
      Matrix.sub_mul, h, Matrix.one_mul, sub_self, Matrix.zero_mul, trace_zero]
  simpa [Matrix.sub_mul, sub_eq_zero] using he

/-- Two equal Gram matrices differ on the right by a coisometry after padding
the second list with null columns. The padding completes the measurement. -/
theorem gram_coisometry {V : Matrix A E ℂ} {W : Matrix A I ℂ}
    (hg : V * Vᴴ = W * Wᴴ) :
    ∃ T : Matrix E (I ⊕ E) ℂ, T * Tᴴ = 1 ∧ V * T = fromCols W 0 := by
  obtain ⟨J,hJ,h⟩ := inner_inverse (isHermitian_mul_conjTranspose_self V)
  have hv := support_identity h (V := V) rfl
  have hw := support_identity h hg.symm
  let U := Vᴴ * J * W
  let P := Vᴴ * J * V
  have hvu : V * U = W := by
    unfold U
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hw]
  have hvp : V * P = V := by
    unfold P
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hv]
  have hp : Pᴴ = P := by
    unfold P
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hJ.eq, Matrix.mul_assoc]
  have hu : U * Uᴴ = P := by
    unfold U
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hJ.eq,
      Matrix.mul_assoc, ← Matrix.mul_assoc W, ← hg, ← Matrix.mul_assoc (V * Vᴴ), hv]
  have hpp : P * P = P := by
    change Vᴴ * J * V * P = P
    rw [Matrix.mul_assoc, hvp]
  refine ⟨fromCols U (1-P),?_,?_⟩
  · rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromCols_mul_fromRows,
      conjTranspose_sub, conjTranspose_one, hp, hu, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_sub, Matrix.mul_one, hpp, sub_self, sub_zero, add_sub_cancel]
  · rw [mul_fromCols, hvu, Matrix.mul_sub, Matrix.mul_one, hvp, sub_self]

end Barrier
