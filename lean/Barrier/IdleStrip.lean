import Barrier.IdleEdge
noncomputable section
open Matrix TwoD TwoD.B Set MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier.Idle
open Multi
open SquareTrace Schatten
set_option linter.unusedSectionVars false
variable {A B D : Type} [Fintype A] [Fintype B] [Fintype D]
  [DecidableEq A] [DecidableEq B] [DecidableEq D]
variable {ρ σ τ X Y T U V : Op A} {a b c u v s t p q r : ℝ}
variable {f g : ℝ → Op A}

open Block Propagation
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
variable {H η ξ : Alg d} {B₀ : Block.Circuit d} {m : ℝ} {k : ℕ}

open Thermal Thermal.Visible
open scoped ComplexConjugate
variable {I : Type} [Fintype I] {P Q R : Finset S} {z : ℂ}
variable {J K : I → Alg d} {W G L M N : Alg d}

open Example
open Complex.HadamardThreeLines

def liftPair (P : Finset S) (η ξ M : Alg d) (z : ℂ) :=
  tilt P η z * M * tiltR P ξ (1/2-z)

theorem pair_edge (hη : η.PosDef) (hξ : ξ.PosDef) (hm : Supported d Pᶜ M)
    (hz : z.re = 0 ∨ z.re = 1/2) :
    hs (liftPair P η ξ M z) ≤ hs M := by
  have := config_ne d
  unfold liftPair
  rcases hz with hz | hz
  · rw [Matrix.mul_assoc]
    apply (hs_left _ _).trans_eq
    rw [CStarRing.norm_of_mem_unitary (tilt_zero P η hz),one_mul,
      ← hs_adj (M * _),conjTranspose_mul,tilt_adj,
      hs_preserve (support_adj hm) (tilt_half P hξ (z := conj (1/2-z)) (by simp [hz])),hs_adj]
  · apply (hs_right _ _).trans_eq
    rw [hs_preserve hm (tilt_half P hη hz),← Matrix.l2_opNorm_conjTranspose,tilt_adj,
      CStarRing.norm_of_mem_unitary (tilt_zero P ξ (z := conj (1/2-z)) (by simp [hz])),mul_one]

theorem pair_diff (P : Finset S) (η ξ M : Alg d) :
    Differentiable ℂ (fun z => vecHS (liftPair P η ξ M z)) := by
  apply (vecHS (ι := Config d)).differentiable.comp
  unfold liftPair tilt tiltR mpow
  apply Differentiable.mul
  · apply Differentiable.mul_const
    have h : Differentiable ℂ (fun z : ℂ => -z) := by fun_prop
    exact (ce_diff (QIT.mlog η)).mul ((ce_diff (QIT.mlog (averageOut P η))).comp h)
  · have h : Differentiable ℂ (fun z : ℂ => 1/2-z) := by fun_prop
    exact ((ce_diff (QIT.mlog (averageOut P ξ))).comp h.neg).mul ((ce_diff (QIT.mlog ξ)).comp h)

def bound (P : Finset S) (η : Alg d) :=
  Real.exp (2*‖QIT.mlog η‖ + 2*‖QIT.mlog (averageOut P η)‖)

theorem tilt_bound (P : Finset S) (η : Alg d) (hz : |z.re| ≤ 2) :
    ‖tilt P η z‖ ≤ bound P η :=
  (cap_power (le_refl _) hz).mul (cap_power (le_refl _) (by rwa [Complex.neg_re,abs_neg]))

theorem pair_bounded (P : Finset S) (η ξ M : Alg d) :
    BddAbove ((norm ∘ (fun z => vecHS (liftPair P η ξ M z))) ''
      verticalClosedStrip 0 (1/2)) := by
  refine ⟨bound P η * hs M * bound P ξ,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  change z.re ∈ Icc (0:ℝ) (1/2) at hz
  rw [Function.comp_apply,vecHS_norm,liftPair]
  have hl : |z.re| ≤ 2 := by rw [abs_of_nonneg hz.1]; linarith [hz.2]
  have hr : |(conj (1/2-z)).re| ≤ 2 := by
    simp only [Complex.conj_re,Complex.sub_re]
    norm_num
    rw [abs_of_nonneg (sub_nonneg.mpr hz.2)]
    linarith [hz.1]
  apply (hs_right _ _).trans
  apply mul_le_mul ((hs_left _ _).trans (mul_le_mul_of_nonneg_right (tilt_bound P η hl)
    (hs_nn _))) _ (norm_nonneg _) (mul_nonneg (Real.exp_pos _).le (hs_nn _))
  rw [← Matrix.l2_opNorm_conjTranspose,tilt_adj]
  exact tilt_bound _ _ hr

end Barrier.Idle


