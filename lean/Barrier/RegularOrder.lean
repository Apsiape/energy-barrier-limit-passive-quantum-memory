import Barrier.RegularSize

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


theorem dust_order {r w a : ℝ} (hr : 0 ≤ r) (hw : 0 ≤ w)
    {W Y : Op A} (hW : IsStrictlyPositive W) (hY : Y.PosSemidef)
    (ha : a ≤ Real.exp r) (he : Y ≤ a • W) :
    let Z := Y + dust r w • W
    IsStrictlyPositive Z ∧ Z ≤ Real.exp (r+1) • W ∧ W ≤ Real.exp (w+6*r+1) • Z := by
  have hd : 0 < dust r w := Real.exp_pos _
  refine ⟨IsStrictlyPositive.nonneg_add hY.nonneg (hW.smul hd),?_,?_⟩
  · apply (add_le_add he le_rfl).trans
    rw [← add_smul]
    apply smul_le_smul_of_nonneg_right _ hW.nonneg
    have ht : dust r w ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    rw [Real.exp_add]
    nlinarith [Real.add_one_le_exp 1,Real.one_le_exp_iff.mpr hr]
  · apply le_trans _ (smul_le_smul_of_nonneg_left (le_add_of_nonneg_left hY.nonneg)
      (Real.exp_pos _).le)
    rw [smul_smul,dust,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_smul]

theorem order_up {r a : ℝ} {G W Y : Op A} (hG : G.IsHermitian)
    (hg : ‖G‖ ≤ Real.exp r) (hc : Commute G W) (hw : W.PosSemidef)
    (he : Y ≤ Real.exp a • W) : G*Y*G ≤ Real.exp (a+2*r) • W := by
  apply (sandwich_mono he hG).trans
  rw [Matrix.mul_smul,Matrix.smul_mul,Real.exp_add,← exp_square,← smul_smul]
  exact smul_le_smul_of_nonneg_left (commuting_sandwich hG hw hc hg) (Real.exp_pos a).le

theorem order_down {r a : ℝ} {G T W Y : Op A} (hG : G.IsHermitian) (hT : T.IsHermitian)
    (hg : G*T = 1) (ht : T*G = 1) (hn : ‖T‖ ≤ Real.exp r)
    (hc : Commute T W) (hw : W.PosSemidef) (he : W ≤ Real.exp a • Y) :
    W ≤ Real.exp (a+2*r) • (G*Y*G) := by
  have hu := (commuting_sandwich hT hw hc hn).trans
    (smul_le_smul_of_nonneg_left he (sq_nonneg _))
  have hv := sandwich_mono hu hG
  rw [sandwich_back ht hg,smul_smul,exp_square,← Real.exp_add,add_comm (2*r),
    Matrix.mul_smul,Matrix.smul_mul] at hv
  exact hv

theorem dust_log [Nonempty A] {G T W Y : Op A} {a r w : ℝ} (hr : 0 ≤ r) (hw : 0 ≤ w)
    (hG : G.IsHermitian) (hT : T.IsHermitian) (hg : G*T = 1) (ht : T*G = 1)
    (hn : ‖G‖ ≤ Real.exp r) (hn' : ‖T‖ ≤ Real.exp r)
    (hc : Commute G W) (hc' : Commute T W)
    (hW : IsStrictlyPositive W) (hY : Y.PosSemidef) (ha : a ≤ Real.exp r) (he : Y ≤ a • W) :
    let Z := Y + dust r w • W
    IsStrictlyPositive Z ∧ IsStrictlyPositive (G*Z*G) ∧
      ∀ c : ℝ, 0 < c →
        ‖-CFC.log (c • (G*Z*G)) - -CFC.log (c • W)‖ ≤ w+8*r+1 := by
  intro Z
  obtain ⟨hz,hu,hd⟩ := dust_order hr hw hW hY ha he
  have hi : IsUnit G := isUnit_iff_exists.mpr ⟨T,hg,ht⟩
  have hb : IsStrictlyPositive (G*Z*G) :=
    IsStrictlyPositive.conjugate_of_isUnit_of_isSelfAdjoint _ _ hi hG hz
  refine ⟨hz,hb,?_⟩
  intro c ch
  apply log_band (hb.smul ch) (hW.smul ch) (by linarith)
  · rw [smul_comm _ c]
    apply smul_le_smul_of_nonneg_left _ ch.le
    apply (order_up hG hn hc hW.nonneg.posSemidef hu).trans
    exact smul_le_smul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) hW.nonneg
  rw [smul_comm _ c]
  apply smul_le_smul_of_nonneg_left _ ch.le
  apply (order_down hG hT hg ht hn' hc' hW.nonneg.posSemidef hd).trans
  exact smul_le_smul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) hb.nonneg

end Schatten
end Barrier

