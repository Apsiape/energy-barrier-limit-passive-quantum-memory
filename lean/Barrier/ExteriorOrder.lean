import Barrier.MixExterior
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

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

open TwoD.B
variable {d : Sites S} {P : Finset S}


theorem exterior_log {W : Alg d} (h : Supported d P W) :
    Supported d P (-(CFC.log W)) := by
  apply support_iff_miss.mpr
  exact fun x hx a b => ((support_iff_miss.mp h x hx a b).cfc_real Real.log).neg_left

theorem log_band [Nonempty A] {T W : Op A} (ht : IsStrictlyPositive T)
    (hw : IsStrictlyPositive W) {u : ℝ} (hu : 0 ≤ u)
    (he : T ≤ Real.exp u • W) (hf : W ≤ Real.exp u • T) :
    ‖-CFC.log T - -CFC.log W‖ ≤ u := by
  have hl := CFC.log_le_log he ht
  have hr := CFC.log_le_log hf hw
  rw [CFC.log_smul' _ (Real.exp_pos _) hw,Real.log_exp,Algebra.algebraMap_eq_smul_one] at hl
  rw [CFC.log_smul' _ (Real.exp_pos _) ht,Real.log_exp,Algebra.algebraMap_eq_smul_one] at hr
  rw [neg_sub_neg]
  have hx : -(u • (1 : Op A)) ≤ CFC.log W - CFC.log T := by
    rw [le_sub_iff_add_le,neg_add_eq_sub,sub_le_iff_le_add']
    exact hl
  have hy : CFC.log W - CFC.log T ≤ u • (1 : Op A) := sub_le_iff_le_add.mpr hr
  apply (IsSelfAdjoint.norm_le_max_of_le_of_le hx hy).trans_eq
  rw [norm_neg,max_self,norm_smul,norm_one,mul_one,Real.norm_of_nonneg hu]

theorem sandwich_mono {X Y : Op A} (he : X ≤ Y) {G : Op A} (hg : G.IsHermitian) :
    G*X*G ≤ G*Y*G := by
  rw [← sub_nonneg,← Matrix.sub_mul,← Matrix.mul_sub]
  have h := (sub_nonneg.mpr he).posSemidef.mul_mul_conjTranspose_same G
  rw [hg.eq] at h
  exact h.nonneg

theorem commuting_sandwich {G W : Op A} (hg : G.IsHermitian) (hw : W.PosSemidef)
    (hc : Commute G W) {r : ℝ} (hr : ‖G‖ ≤ r) :
    G*W*G ≤ (r^2) • W := by
  let V := CFC.sqrt W
  have hv : V.IsHermitian := (CFC.sqrt_nonneg W).posSemidef.isHermitian
  have hh : V*V = W := CFC.sqrt_mul_sqrt_self W hw.nonneg
  have ht : Commute V G := by
    unfold V
    rw [CFC.sqrt_eq_real_sqrt _ hw.nonneg,cfcₙ_eq_cfc Real.continuous_sqrt.continuousOn
      Real.sqrt_zero]
    exact hc.symm.cfc_real _
  have he : G*G ≤ (r^2) • (1 : Op A) := by
    have hh' := CStarAlgebra.norm_le_iff_le_algebraMap (Gᴴ * G) (sq_nonneg r)
      (posSemidef_conjTranspose_mul_self _).nonneg
    rw [Algebra.algebraMap_eq_smul_one,hg.eq] at hh'
    exact hh'.mp ((norm_mul_le _ _).trans (by rw [sq]; exact mul_self_le_mul_self (norm_nonneg _) hr))
  have hb := sandwich_mono he hv
  rw [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,hh,← Matrix.mul_assoc,ht.eq,
    Matrix.mul_assoc G V,Matrix.mul_assoc,Matrix.mul_assoc V,← ht.eq,
    ← Matrix.mul_assoc V,hh,← Matrix.mul_assoc] at hb
  exact hb

end Schatten
end Barrier

