import Barrier.ProduceLimit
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

theorem lower_bound [Nonempty A] {X W : Op A} (hx : X.PosDef) (hw : W.IsHermitian) :
    ∃ a : ℝ, 0 < a ∧ a • W ≤ X := by
  obtain ⟨r,hr,he⟩ : ∃ r > 0, algebraMap ℝ (Op A) r ≤ X :=
    (CFC.exists_pos_algebraMap_le_iff X).2 fun _ h => hx.isStrictlyPositive.spectrum_pos h
  have hu := IsSelfAdjoint.le_algebraMap_norm_self W hw
  rw [Algebra.algebraMap_eq_smul_one] at hu he
  let a := r / (1 + ‖W‖)
  have ha : 0 < a := by unfold a; positivity
  have hb : a * ‖W‖ ≤ r := by
    unfold a
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    nlinarith
  refine ⟨a,ha,(smul_le_smul_of_nonneg_left hu ha.le).trans ?_⟩
  rw [smul_smul]
  exact (smul_le_smul_of_nonneg_right hb zero_le_one).trans he

theorem extend_pos (F : Channel S S) {X : Op (A × S)} (hX : X.PosSemidef) :
    (extend F.act X).PosSemidef := by
  have he : extend F.act X = ∑ i, extend (fun Y => F.K i * Y * (F.K i)ᴴ) X := by
    ext
    simp [extend,Channel.act,Matrix.sum_apply]
  rw [he]
  apply posSemidef_sum
  intro i _
  rw [Barrier.extend_iso]
  exact hX.mul_mul_conjTranspose_same _

theorem extend_sub (M : SuperC S) (X Y : Op (A × S)) (r : ℝ) :
    extend M (X - r • Y) = extend M X - r • extend M Y := by
  ext ⟨a,i⟩ ⟨b,j⟩
  change M (block (X - r • Y) a b) i j = M (block X a b) i j - r • M (block Y a b) i j
  rw [show block (X - r • Y) a b = block X a b - r • block Y a b from rfl,
    map_sub,← Complex.coe_smul,map_smul,Complex.coe_smul]
  rfl

theorem extend_fixed (A : Type) [Fintype A] [DecidableEq A] {M : SuperC S} {W : Op S}
    (h : M W = W) : extend M ((1:Op A) ⊗ₖ W) = (1:Op A) ⊗ₖ W := by
  ext ⟨a,i⟩ ⟨b,j⟩
  have hb : block ((1:Op A) ⊗ₖ W) a b = (1:Op A) a b • W := by
    ext
    simp [block,kroneckerMap_apply]
  change M (block _ a b) i j = _
  rw [hb,map_smul,h]
  rfl

end Barrier.Production

