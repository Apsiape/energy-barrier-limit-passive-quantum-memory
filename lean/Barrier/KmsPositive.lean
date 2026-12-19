import Barrier.KmsTensor
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder ComplexConjugate
open TwoD TwoD.B
namespace Barrier.Production
open Schatten
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]
  {K H U : Op S} {β t u v T : ℝ} {P : Propagator S} {L : ℝ → SuperC S}

theorem kms_pos (hk : K.IsHermitian) (X : Op S) :
    0 ≤ (kms (boltz (1/2) K) X X).re := by
  have h := (Thermal.Visible.boltz_pd hk (1/2)).posSemidef
  rw [kms,Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_assoc Xᴴ]
  exact trace_mul_pos h.nonneg (h.conjTranspose_mul_mul_same X).nonneg

theorem kernel_pos [Nonempty S] (hk : (β • H).IsHermitian)
    (f : FilterData) (B X : Op S) (l v : ℝ) :
    0 ≤ kernel f β H B X l v := by
  unfold kernel
  dsimp only
  apply div_nonneg _ (Real.cosh_pos _).le
  apply nonneg_of_mul_nonneg_right _ (mass_pos hk)
  rw [kms_unscale hk]
  exact kms_pos hk _

variable {d : Sites S}

theorem dissipation_pos {H : Alg d} (hk : (β • H).IsHermitian)
    (f : FilterData) (F : Tests d) (X : Alg d) :
    0 ≤ dissipation f β H F X := by
  let := config_ne d
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    integral_nonneg fun _ => integral_nonneg fun _ => kernel_pos hk _ _ _ _ _

def form (f : FilterData) (β : ℝ) (H : Alg d) (F : Tests d)
    (X : Op (A × Config d)) : ℝ :=
  ∑ a, ∑ b, partition β H * dissipation f β H F (block X a b)

theorem form_pos {H : Alg d} (hk : (β • H).IsHermitian)
    (f : FilterData) (F : Tests d) (X : Op (A × Config d)) :
    0 ≤ form f β H F X := by
  let := config_ne d
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    mul_nonneg (mass_pos hk).le (dissipation_pos hk _ _ _)


end Barrier.Production

