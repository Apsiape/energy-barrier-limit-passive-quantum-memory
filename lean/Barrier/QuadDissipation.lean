import Barrier.QuadForm
import Barrier.PulseRotate

/-! The dissipation form and the joint form after any rotation are Hermitian quadratic forms
in the sense of `Quad.IsQuad`, using only the finiteness clause of the dynamics. -/

noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder ComplexConjugate
open TwoD TwoD.B
namespace Barrier.Production
open Quad
set_option linter.unusedSectionVars false

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem isQuad_of_sesq (B : Op ι → Op ι → ℂ) (hl : ∀ X X' Y, B (X + X') Y = B X Y + B X' Y)
    (hr : ∀ X Y Y', B X (Y + Y') = B X Y + B X Y')
    (sl : ∀ (a : ℂ) X Y, B (a • X) Y = star a * B X Y)
    (sr : ∀ (a : ℂ) X Y, B X (a • Y) = a * B X Y) : IsQuad (fun X => (B X X).re) := by
  refine ⟨fun p q => B (unit p) (unit q), fun X => ?_⟩
  have h0l : ∀ Y, B 0 Y = 0 := fun Y => by simpa using sl 0 0 Y
  have h0r : ∀ X, B X 0 = 0 := fun X => by simpa using sr 0 X 0
  have suml : ∀ (s : Finset (ι × ι)) (f : ι × ι → Op ι) Y,
      B (∑ t ∈ s, f t) Y = ∑ t ∈ s, B (f t) Y := by
    intro s f Y
    induction s using Finset.cons_induction with
    | empty => simp [h0l]
    | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, hl, ih]
  have sumr : ∀ (s : Finset (ι × ι)) (f : ι × ι → Op ι) Y,
      B Y (∑ t ∈ s, f t) = ∑ t ∈ s, B Y (f t) := by
    intro s f Y
    induction s using Finset.cons_induction with
    | empty => simp [h0r]
    | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, hr, ih]
  show (B X X).re = _
  congr 1
  conv_lhs => rw [expand X]
  rw [suml]
  simp only [sesq]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [sumr]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [sl, sr]
  ring

theorem kms_add_left (W X X' Y : Op ι) : kms W (X + X') Y = kms W X Y + kms W X' Y := by
  simp only [kms, conjTranspose_add, Matrix.mul_add, Matrix.add_mul, trace_add]

theorem kms_add_right (W X Y Y' : Op ι) : kms W X (Y + Y') = kms W X Y + kms W X Y' := by
  simp only [kms, Matrix.mul_add, trace_add]

theorem kms_smul_left (W X Y : Op ι) (a : ℂ) : kms W (a • X) Y = star a * kms W X Y := by
  simp only [kms, conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul, trace_smul, smul_eq_mul]

theorem kms_smul_right (W X Y : Op ι) (a : ℂ) : kms W X (a • Y) = a * kms W X Y := by
  simp only [kms, Matrix.mul_smul, trace_smul, smul_eq_mul]

theorem bracket_add (R X X' : Op ι) : bracket R (X + X') = bracket R X + bracket R X' := by
  simp only [bracket, Matrix.mul_add, Matrix.add_mul]; abel

theorem bracket_smul (R X : Op ι) (a : ℂ) : bracket R (a • X) = a • bracket R X := by
  simp only [bracket, Matrix.mul_smul, Matrix.smul_mul, smul_sub]

theorem kernel_quad (f : FilterData) (β : ℝ) (H A : Op ι) (l v : ℝ) :
    IsQuad (fun X => kernel f β H A X l v) := by
  let R := rotation (β • H) v (tilt f β (β • H) A l)
  let c : ℂ := (Real.cosh (2 * Real.pi * v) : ℂ)
  let B : Op ι → Op ι → ℂ := fun X Y => kms (G β H) (bracket R X) (bracket R Y) / c
  have h := isQuad_of_sesq B
    (fun X X' Y => by simp only [B, bracket_add, kms_add_left, add_div])
    (fun X Y Y' => by simp only [B, bracket_add, kms_add_right, add_div])
    (fun a X Y => by simp only [B, bracket_smul, kms_smul_left, mul_div_assoc])
    (fun a X Y => by simp only [B, bracket_smul, kms_smul_right, mul_div_assoc])
  convert h using 2 with X
  simp only [B, c, kernel, Complex.div_ofReal_re]
  rfl

variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

theorem dissipation_quad {f : FilterData} {β : ℝ} {H : Alg d} {F : Tests d}
    (hf : FormFinite f β H F) : IsQuad (dissipation f β H F) := by
  have hx : ∀ x j, IsQuad (fun X => ∫ l, (∫ v, kernel f β H (letter F x j) X l v) ∂labelLaw f) := by
    intro x j
    apply IsQuad.integral
    · have hae : ∀ M : Alg d, ∀ᵐ l ∂labelLaw f, Integrable (kernel f β H (letter F x j) M l) :=
        fun M => (hf M x j).1
      have hall : ∀ᵐ l ∂labelLaw f, ∀ p q : Config d × Config d,
          Integrable (kernel f β H (letter F x j) (unit p + unit q) l) ∧
          Integrable (kernel f β H (letter F x j) (unit p - unit q) l) ∧
          Integrable (kernel f β H (letter F x j) (unit p + Complex.I • unit q) l) ∧
          Integrable (kernel f β H (letter F x j) (unit p - Complex.I • unit q) l) := by
        rw [ae_all_iff]; intro p
        rw [ae_all_iff]; intro q
        filter_upwards [hae (unit p + unit q), hae (unit p - unit q),
          hae (unit p + Complex.I • unit q), hae (unit p - Complex.I • unit q)] with l h1 h2 h3 h4
        exact ⟨h1, h2, h3, h4⟩
      filter_upwards [hall] with l hl
      exact IsQuad.integral (Eventually.of_forall fun v => kernel_quad f β H _ l v) hl
    · intro p q
      exact ⟨(hf _ x j).2, (hf _ x j).2, (hf _ x j).2, (hf _ x j).2⟩
  have hs : IsQuad (fun X => ∑ x, ∑ j, ∫ l, (∫ v, kernel f β H (letter F x j) X l v) ∂labelLaw f) :=
    isQuad_sum _ _ fun x _ => isQuad_sum _ _ fun j _ => hx x j
  exact hs

variable {A : Type} [Fintype A] [DecidableEq A]

/-- Taking one block is linear. -/
def blockLin (a c : A) : Op (A × S) →ₗ[ℂ] Op S where
  toFun X := block X a c
  map_add' X Y := by ext; simp [block]
  map_smul' r X := by ext; simp [block]

theorem block_extend (W : SuperC S) (X : Op (A × S)) (a c : A) :
    block (extend W X) a c = W (block X a c) := rfl

/-- The joint form after a fixed rotation is a quadratic form of the joint matrix. -/
theorem rotated_form_quad {f : FilterData} {β : ℝ} {H : Alg d} {F : Tests d}
    (hf : FormFinite f β H F) (W : SuperC (Config d)) :
    IsQuad (fun X : Op (A × Config d) => form f β H F (extend W X)) := by
  have h : ∀ a c : A, IsQuad (fun X : Op (A × Config d) =>
      partition β H * dissipation f β H F (W (block X a c))) := fun a c =>
    ((dissipation_quad hf).comp ((W : Alg d →ₗ[ℂ] Alg d) ∘ₗ blockLin a c)).const_mul _
  have hs := isQuad_sum Finset.univ _ fun a _ => isQuad_sum Finset.univ _ fun c _ => h a c
  convert hs using 2 with X
  rfl

end Barrier.Production
