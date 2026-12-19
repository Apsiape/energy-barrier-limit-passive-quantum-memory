import Barrier.Batch

noncomputable section
open Matrix TwoD Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]

open Filter Topology SquareTrace
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- A positive inner inverse. Its action off the support will not matter. -/
theorem positive_inverse {X : Op A} (h : 0 ≤ X) :
    ∃ J : Op A, 0 ≤ J ∧ X * J * X = X := by
  obtain ⟨K,hk,he⟩ := inner_inverse h.posSemidef.isHermitian
  refine ⟨Kᴴ * X * K,(h.posSemidef.conjTranspose_mul_mul_same _).nonneg,?_⟩
  rw [hk.eq,← Matrix.mul_assoc,← Matrix.mul_assoc,he,he]

theorem sqrt_supported {Y T : Op A} (h : 0 ≤ Y) (he : Y * T = Y) :
    CFC.sqrt Y * T = CFC.sqrt Y := by
  have hx : CFC.sqrt Y * (T-1) = 0 := by
    apply Matrix.conjTranspose_mul_self_eq_zero.mp
    rw [conjTranspose_mul,sqrt_adj,Matrix.mul_assoc,← Matrix.mul_assoc (CFC.sqrt Y),
      CFC.sqrt_mul_sqrt_self _ h,Matrix.mul_sub,he,Matrix.mul_one,
      sub_self, Matrix.mul_zero]
  rwa [Matrix.mul_sub,Matrix.mul_one,sub_eq_zero] at hx

/-- A support-safe version of the weighted Hilbert–Schmidt comparison in
Appendix A. The argument only uses a factorization of the difference. -/
theorem root_gap_control {Y W M : Op A} (h : State Y) (g : State W)
    (hm : M * W = Y-W) :
    hsSq (CFC.sqrt Y - CFC.sqrt W) ≤ weightSq W M := by
  let X := CFC.sqrt Y
  let H := CFC.sqrt W
  let D := X-H
  let Z := M*H
  have hh : H * H = W := CFC.sqrt_mul_sqrt_self _ g.1.nonneg
  have hx : X * X = Y := CFC.sqrt_mul_sqrt_self _ h.1.nonneg
  obtain ⟨K,hk,hkh⟩ := positive_inverse (show 0 ≤ H from CFC.sqrt_nonneg _)
  have hw : W * (K * H) = W := by
    rw [← hh,Matrix.mul_assoc,← Matrix.mul_assoc H K,hkh]
  have hy : Y * (K * H) = Y := by
    rw [show Y = M * W + W by rw [hm,sub_add_cancel],Matrix.add_mul,Matrix.mul_assoc,hw]
  have hz : (Z-D) * H = X * D := by
    unfold D Z
    rw [Matrix.sub_mul,Matrix.mul_assoc,hh,hm,Matrix.sub_mul,hh,Matrix.mul_sub,hx]
    abel
  have hs : D * (K * H) = D := by
    have hX : X * (K * H) = X := sqrt_supported h.1.nonneg hy
    have hH : H * (K * H) = H := sqrt_supported g.1.nonneg hw
    unfold D
    rw [Matrix.sub_mul,hX,hH]
  have hp : 0 ≤ overlap D (Z-D) := by
    have he : (H * K) * Dᴴ = Dᴴ := by
      have hh' := congrArg Matrix.conjTranspose hs
      rw [conjTranspose_mul,conjTranspose_mul,show Hᴴ = H from sqrt_adj _,
        hk.posSemidef.isHermitian.eq] at hh'
      exact hh'
    have hg := (show 0 ≤ X from CFC.sqrt_nonneg _).posSemidef.conjTranspose_mul_mul_same D
    rw [overlap,← he,Matrix.mul_assoc,trace_mul_comm (H * K),← Matrix.mul_assoc,
      Matrix.mul_assoc Dᴴ (Z-D),hz,← Matrix.mul_assoc]
    exact trace_mul_pos hg.nonneg hk
  have hh' : H * Hᴴ = W := by rw [show Hᴴ = H from sqrt_adj _,hh]
  rw [weight_gram hh']
  change overlap D D ≤ overlap Z Z
  have hn := overlap_nonneg (Z-D)
  rw [overlap_sub_right] at hp
  rw [overlap_sub_left,overlap_sub_right Z Z D,overlap_sub_right D Z D,overlap_symm Z D] at hn
  linarith

theorem purified_weight {Y W M : Op A} (h : State Y) (g : State W)
    (hm : M * W = Y-W) : purified Y W ^ 2 ≤ weightSq W M := by
  apply le_trans _ (root_gap_control h g hm)
  have hl : CFC.sqrt Y * (CFC.sqrt Y)ᴴ = Y := by
    rw [sqrt_adj,CFC.sqrt_mul_sqrt_self _ h.1.nonneg]
  have hr : CFC.sqrt W * (CFC.sqrt W)ᴴ = W := by
    rw [sqrt_adj,CFC.sqrt_mul_sqrt_self _ g.1.nonneg]
  have ht := overlap_le h g hl hr
  rw [purified_sq h g,unit_hs_gap (overlap_unit h hl) (overlap_unit g hr)]
  nlinarith [sq_nonneg (1 - fidelity Y W)]

end Barrier


