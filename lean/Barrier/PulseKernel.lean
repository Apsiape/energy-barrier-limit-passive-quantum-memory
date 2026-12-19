import Barrier.PulseError

/-! The joint dissipation kernel on the middle line, summed over reference blocks and multiplied
by the partition factor and the rotation weight, is the square Hilbert–Schmidt norm of the joint
error E_w of the filtered letter at the shifted time t = v - y/2. This is the integrand of
b_j(t,ℓ)² in Lemma 4.4 of the cited production estimate. -/

noncomputable section
open Matrix
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open TwoD TwoD.B
namespace Barrier.Production
set_option linter.unusedSectionVars false

variable {ι : Type} [Fintype ι] [DecidableEq ι] {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜]

theorem withSystem_flow (K : Op ι) (z : ℂ) :
    withSystem 𝒜 (flow K z) = flow (withSystem 𝒜 K) z :=
  (flow_map QIT.oneKron K z).symm

theorem withSystem_mul (X Y : Op ι) :
    withSystem 𝒜 (X * Y) = withSystem 𝒜 X * withSystem 𝒜 Y :=
  map_mul QIT.oneKron X Y

theorem withSystem_boltz (K : Op ι) :
    withSystem 𝒜 (boltz (1/2) K) = boltz (1/2) (withSystem 𝒜 K) := by
  rw [boltz_half_flow, boltz_half_flow, withSystem_flow]

theorem withSystem_rotation (K M : Op ι) (v : ℝ) :
    withSystem 𝒜 (rotation K v M) = rotation (withSystem 𝒜 K) v (withSystem 𝒜 M) := by
  rw [rotation_flow, rotation_flow, withSystem_mul, withSystem_mul, withSystem_flow,
    withSystem_flow]

theorem withSystem_gam (K M : Op ι) (w : ℂ) :
    withSystem 𝒜 (gam K w M) = gam (withSystem 𝒜 K) w (withSystem 𝒜 M) := by
  rw [gam, gam, withSystem_mul, withSystem_mul, withSystem_flow, withSystem_flow]

theorem real_exp_flow (K : Op ι) (r : ℝ) : NormedSpace.exp (r • K) = flow K (r : ℂ) := by
  rw [flow, Complex.coe_smul]

theorem tilt_gam (f : FilterData) (β : ℝ) (K A : Op ι) (l : ℝ) :
    tilt f β K A l = gam K (1/4) (adCalc K (fun x => mult β l x f) A) := by
  rw [tilt, gam, real_exp_flow, real_exp_flow]
  congr 2
  · push_cast; ring_nf
  · push_cast; ring_nf

theorem block_sub (X Y : Op (𝒜 × ι)) (a b : 𝒜) :
    block (X - Y) a b = block X a b - block Y a b := by
  ext; simp [block]

theorem block_bracket (R : Op ι) (X : Op (𝒜 × ι)) (a b : 𝒜) :
    block (bracket (withSystem 𝒜 R) X) a b = bracket R (block X a b) := by
  rw [bracket, bracket, block_sub, block_left, block_right]

/-- The joint middle-line kernel as a Hilbert–Schmidt square of the joint error. -/
theorem joint_kernel [Nonempty ι] {β : ℝ} {H : Op ι} (hk : (β • H).IsHermitian)
    (f : FilterData) (A : Op ι) (σ : Op (𝒜 × ι)) (y l v : ℝ) :
    ∑ a, ∑ b, partition β H *
        kernel f β H A (block (pulse (withSystem 𝒜 (β • H)) σ (edgePoint y)) a b) l v *
          Real.cosh (2 * Real.pi * v) =
      (trace ((errW (withSystem 𝒜 (β • H)) σ (edgePoint y)
          (rotation (withSystem 𝒜 (β • H)) (v - y/2)
            (withSystem 𝒜 (adCalc (β • H) (fun x => mult β l x f) A))))ᴴ *
        errW (withSystem 𝒜 (β • H)) σ (edgePoint y)
          (rotation (withSystem 𝒜 (β • H)) (v - y/2)
            (withSystem 𝒜 (adCalc (β • H) (fun x => mult β l x f) A))))).re := by
  set K := β • H
  set X := pulse (withSystem 𝒜 K) σ (edgePoint y)
  set R := rotation K v (tilt f β K A l)
  have hc : Real.cosh (2 * Real.pi * v) ≠ 0 := (Real.cosh_pos _).ne'
  have h1 : ∀ a b, partition β H * kernel f β H A (block X a b) l v *
      Real.cosh (2 * Real.pi * v) =
      (kms (boltz (1/2) K) (bracket R (block X a b)) (bracket R (block X a b))).re := by
    intro a b
    rw [← kms_unscale hk]
    simp only [kernel]
    field_simp
    rfl
  simp_rw [h1]
  rw [← (by simp_rw [block_bracket] :
      (∑ a, ∑ b, (kms (boltz (1/2) K) (block (bracket (withSystem 𝒜 R) X) a b)
        (block (bracket (withSystem 𝒜 R) X) a b)).re) =
      ∑ a, ∑ b, (kms (boltz (1/2) K) (bracket R (block X a b)) (bracket R (block X a b))).re)]
  rw [← kms_blocks, withSystem_boltz]
  have hR : withSystem 𝒜 R = rotation (withSystem 𝒜 K) v
      (gam (withSystem 𝒜 K) (1/4) (withSystem 𝒜 (adCalc K (fun x => mult β l x f) A))) := by
    rw [withSystem_rotation, tilt_gam, withSystem_gam]
  rw [hR, kms_pulse (herm_system 𝒜 hk)]

end Barrier.Production
