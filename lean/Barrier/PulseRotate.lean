import Barrier.JointFloor

/-! Equivariance of the pulse under the closed rotation group: every element of the closure
fixes K, is implemented by a unitary commuting with K, and therefore commutes with the
symmetric Gibbs factors and with complex powers of a faithful joint state. -/

noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder ComplexConjugate
open TwoD TwoD.B
namespace Barrier.Production
open Schatten
set_option linter.unusedSectionVars false
variable {A S : Type} [Fintype A] [Fintype S] [DecidableEq A] [DecidableEq S] {K : Op S}

theorem rotation_fixes (hk : K.IsHermitian) (t : ℝ) : rotation K t K = K := by
  have h1 : Commute (NormedSpace.exp ((Complex.I * t) • K)) K :=
    ((Commute.refl K).smul_left (Complex.I * t)).exp_left
  change NormedSpace.exp ((Complex.I * t) • K) * K * NormedSpace.exp ((-(Complex.I * t)) • K) = K
  rw [h1.eq, Matrix.mul_assoc, ← flow, ← flow]
  have h2 : flow K (Complex.I * t) * flow K (-(Complex.I * t)) = 1 := by
    rw [← flow_add, add_neg_cancel, flow_zero]
  rw [h2, Matrix.mul_one]

theorem rot_fixes (hk : K.IsHermitian) (V : Rotations K) : rotMap V K = K := by
  have hr : range (rotation K) ⊆ {W : SuperC S | W K = K} := by
    rintro _ ⟨t, rfl⟩
    exact rotation_fixes hk t
  have hc : IsClosed {W : SuperC S | W K = K} :=
    isClosed_eq (by fun_prop) continuous_const
  exact closure_minimal hr hc V.property

theorem rot_commutes (hk : K.IsHermitian) (V : Rotations K) :
    ∃ U ∈ unitary (Op S), implements U (rotMap V) ∧ Commute U K := by
  obtain ⟨U, hu, hi⟩ := closed_rotor hk V
  refine ⟨U, hu, hi, ?_⟩
  have h := (hi K).symm.trans (rot_fixes hk V)
  have hU : Uᴴ * U = 1 := hu.1
  change U * K = K * U
  calc U * K = U * K * (Uᴴ * U) := by rw [hU, Matrix.mul_one]
    _ = (U * K * Uᴴ) * U := by simp only [Matrix.mul_assoc]
    _ = K * U := by rw [h]

/-- Unitary conjugation of the joint system by the identity on A and U on S. -/
theorem extend_rot (hk : K.IsHermitian) (V : Rotations K) :
    ∃ W : Op (A × S), W ∈ unitary (Op (A × S)) ∧ Commute W (withSystem A K) ∧
      ∀ X : Op (A × S), extend (rotMap V) X = W * X * Wᴴ := by
  obtain ⟨U, hu, hi, hc⟩ := rot_commutes hk V
  refine ⟨(1 : Op A) ⊗ₖ U, ?_, ?_, fun X => ?_⟩
  · refine ⟨?_, ?_⟩
    · change star ((1 : Op A) ⊗ₖ U) * ((1 : Op A) ⊗ₖ U) = 1
      rw [star_eq_conjTranspose, conjTranspose_kronecker, conjTranspose_one,
        ← mul_kronecker_mul, Matrix.one_mul, show Uᴴ * U = 1 from hu.1, one_kronecker_one]
    · change ((1 : Op A) ⊗ₖ U) * star ((1 : Op A) ⊗ₖ U) = 1
      rw [star_eq_conjTranspose, conjTranspose_kronecker, conjTranspose_one,
        ← mul_kronecker_mul, Matrix.one_mul, show U * Uᴴ = 1 from hu.2, one_kronecker_one]
  · change ((1 : Op A) ⊗ₖ U) * ((1 : Op A) ⊗ₖ K) = ((1 : Op A) ⊗ₖ K) * ((1 : Op A) ⊗ₖ U)
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, hc.eq]
  · rw [← extend_iso]
    exact congrArg (fun f => extend f X) (funext hi)

theorem flow_fixed {W J : Op (A × S)} (hw : W ∈ unitary (Op (A × S))) (hc : Commute W J)
    (z : ℂ) : W * flow J z * Wᴴ = flow J z := by
  have h1 : Commute W (flow J z) := (hc.smul_right z).exp_right
  rw [h1.eq, Matrix.mul_assoc, show W * Wᴴ = 1 from hw.2, Matrix.mul_one]

theorem mpow_conj {W : Op (A × S)} (hw : W ∈ unitary (Op (A × S))) {ρ : Op (A × S)}
    (hp : ρ.PosDef) (z : ℂ) : W * mpow ρ z * Wᴴ = mpow (W * ρ * Wᴴ) z := by
  let u : Matrix.unitaryGroup (A × S) ℂ := ⟨W, hw⟩
  have hl := QIT.mlog_unitary_conj u hp
  have hs : star W = Wᴴ := rfl
  have hinv : W⁻¹ = Wᴴ := Matrix.inv_eq_left_inv hw.1
  simp only [u, hs] at hl
  rw [mpow, mpow, flow, flow, hl, ← hinv]
  have he : z • (W * QIT.mlog ρ * W⁻¹) = W * (z • QIT.mlog ρ) * W⁻¹ := by
    rw [Matrix.mul_smul, Matrix.smul_mul]
  have hunit : IsUnit W := ⟨⟨W, Wᴴ, hw.2, hw.1⟩, rfl⟩
  rw [he, Matrix.exp_conj _ _ hunit]

/-- The pulse of a rotated faithful state is the rotated pulse. -/
theorem pulse_rotate (hk : K.IsHermitian) (V : Rotations K) {ρ : Op (A × S)}
    (hp : ρ.PosDef) (z : ℂ) :
    extend (rotMap V) (pulse (withSystem A K) ρ z) =
      pulse (withSystem A K) (extend (rotMap V) ρ) z := by
  obtain ⟨W, hw, hc, he⟩ := extend_rot (A := A) hk V
  rw [he, he]
  have hW : Wᴴ * W = 1 := hw.1
  unfold pulse
  rw [← mpow_conj hw hp z]
  conv_rhs => rw [← flow_fixed hw hc (z/2)]
  calc W * (flow (withSystem A K) (z / 2) * mpow ρ z * flow (withSystem A K) (z / 2)) * Wᴴ =
      (W * flow (withSystem A K) (z / 2) * Wᴴ) * (W * mpow ρ z * Wᴴ) *
        (W * flow (withSystem A K) (z / 2) * Wᴴ) := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Wᴴ W, hW, Matrix.one_mul, ← Matrix.mul_assoc Wᴴ W, hW,
          Matrix.one_mul]
    _ = _ := by rw [flow_fixed hw hc (z/2)]

end Barrier.Production
