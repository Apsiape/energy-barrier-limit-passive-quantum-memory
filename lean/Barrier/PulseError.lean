import Barrier.OneRotation

/-! The first identity of the interpolation lemma (Lemma 4.4 of the cited production estimate):
on the middle line w = 1/2 + iy, the Gibbs-weighted commutator of a rotated tilted operator with
the pulse is the error E_w of the operator rotated to time t = v - y/2, between two unitary
imaginary powers of the Gibbs factor. The KMS square norm is the square Hilbert-Schmidt norm
of the quarter-weighted operator. -/

noncomputable section
open Matrix
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open TwoD TwoD.B
namespace Barrier.Production
set_option linter.unusedSectionVars false

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Imaginary-time conjugation Γ_w(A) = e^{wK} A e^{-wK}. -/
def gam (K : Op ι) (w : ℂ) (A : Op ι) : Op ι := flow K w * A * flow K (-w)

/-- The error E_w(A) = A ρ^w - ρ^w Γ_w(A). -/
def errW (K ρ : Op ι) (w : ℂ) (A : Op ι) : Op ι := A * mpow ρ w - mpow ρ w * gam K w A

theorem gam_mul (K : Op ι) (w : ℂ) (A B : Op ι) : gam K w (A * B) = gam K w A * gam K w B := by
  have h : flow K (-w) * flow K w = 1 := by rw [← flow_add, neg_add_cancel, flow_zero]
  simp only [gam, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (flow K (-w)) (flow K w), h, Matrix.one_mul]

/-- The product rule E_w(AB) = A E_w(B) + E_w(A) Γ_w(B). -/
theorem errW_mul (K ρ : Op ι) (w : ℂ) (A B : Op ι) :
    errW K ρ w (A * B) = A * errW K ρ w B + errW K ρ w A * gam K w B := by
  simp only [errW, gam_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  abel

theorem flow_mul_flow (K : Op ι) (a b : ℂ) (X : Op ι) :
    flow K a * (flow K b * X) = flow K (a + b) * X := by
  rw [← Matrix.mul_assoc, ← flow_add]

theorem rotation_flow (K : Op ι) (v : ℝ) (A : Op ι) :
    rotation K v A = flow K (Complex.I * v) * A * flow K (-(Complex.I * v)) := rfl

/-- First identity of Lemma 4.4, with τ = e^{-K} and τ^c = flow K (-c). -/
theorem weighted_commutator (K ρ J : Op ι) (v y : ℝ) :
    flow K (-(1/4)) * bracket (rotation K v (gam K (1/4) J)) (pulse K ρ (edgePoint y)) *
      flow K (-(1/4)) =
    flow K (Complex.I * y / 2) *
      errW K ρ (edgePoint y) (rotation K (v - y/2) J) * flow K (Complex.I * y / 2) := by
  have hw : edgePoint y = 1/2 + y * Complex.I := by
    apply Complex.ext <;> simp [edgePoint]
  simp only [bracket, errW, gam, pulse, rotation_flow, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_assoc, flow_mul_flow, ← flow_add]
  rw [hw]
  push_cast
  ring_nf

theorem boltz_half_flow (K : Op ι) : boltz (1/2) K = flow K (-(1/2)) := by
  rw [boltz, flow, ← Complex.coe_smul]
  congr 2
  push_cast
  ring

/-- The KMS square norm is the square Hilbert–Schmidt norm of the quarter-weighted operator. -/
theorem kms_quarter {K : Op ι} (hk : K.IsHermitian) (Y : Op ι) :
    kms (boltz (1/2) K) Y Y =
      trace ((flow K (-(1/4)) * Y * flow K (-(1/4)))ᴴ * (flow K (-(1/4)) * Y * flow K (-(1/4)))) := by
  have hF : (flow K (-(1/4)))ᴴ = flow K (-(1/4)) := by
    rw [flow_adj hk]
    congr 1
    apply Complex.ext <;> simp
  have hB : flow K (-(1/4)) * flow K (-(1/4)) = boltz (1/2) K := by
    rw [boltz_half_flow, ← flow_add]
    congr 1
    ring
  set F := flow K (-(1/4))
  rw [kms, ← hB, conjTranspose_mul, conjTranspose_mul, hF]
  have e1 : trace (F * F * Yᴴ * (F * F) * Y) = trace (Yᴴ * (F * F) * Y * (F * F)) := by
    rw [show F * F * Yᴴ * (F * F) * Y = (F * F) * (Yᴴ * (F * F) * Y) by
      simp only [Matrix.mul_assoc], trace_mul_comm]
  have e2 : trace (F * (Yᴴ * F) * (F * Y * F)) = trace (Yᴴ * (F * F) * Y * (F * F)) := by
    rw [show F * (Yᴴ * F) * (F * Y * F) = F * (Yᴴ * (F * F) * Y * F) by
      simp only [Matrix.mul_assoc], trace_mul_comm]
    congr 1
    simp only [Matrix.mul_assoc]
  rw [e1, e2]

/-- Hilbert–Schmidt square norms are invariant under multiplication by unitaries on both sides. -/
theorem hs_unitary {U V E : Op ι} (hu : U ∈ unitary (Op ι)) (hv : V ∈ unitary (Op ι)) :
    trace ((U * E * V)ᴴ * (U * E * V)) = trace (Eᴴ * E) := by
  have hU : Uᴴ * U = 1 := hu.1
  have hV : V * Vᴴ = 1 := hv.2
  rw [conjTranspose_mul, conjTranspose_mul]
  have e : Vᴴ * (Eᴴ * Uᴴ) * (U * E * V) = Vᴴ * (Eᴴ * E * V) := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, hU, Matrix.one_mul]
  rw [e, trace_mul_comm, Matrix.mul_assoc, hV, Matrix.mul_one]

/-- The KMS kernel of a rotated tilted operator against the pulse on the middle line is the
square Hilbert–Schmidt norm of the error at the shifted real time. -/
theorem kms_pulse {K : Op ι} (hk : K.IsHermitian) (ρ J : Op ι) (v y : ℝ) :
    kms (boltz (1/2) K) (bracket (rotation K v (gam K (1/4) J)) (pulse K ρ (edgePoint y)))
        (bracket (rotation K v (gam K (1/4) J)) (pulse K ρ (edgePoint y))) =
      trace ((errW K ρ (edgePoint y) (rotation K (v - y/2) J))ᴴ *
        errW K ρ (edgePoint y) (rotation K (v - y/2) J)) := by
  rw [kms_quarter hk, weighted_commutator]
  have hu : flow K (Complex.I * y / 2) ∈ unitary (Op ι) :=
    flow_unitary hk (by simp)
  exact hs_unitary hu hu

end Barrier.Production
