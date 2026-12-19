import Barrier.RecoverRelative
/- Adapted from LaneB/OrderError of the square-tori release, DOI 10.5281/zenodo.25365332. -/
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
open TwoD TwoD.B
namespace Barrier.Thermal.Visible
open LightCone Schatten SquareTrace
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

theorem herm_order {X : Op ι} (hx : X.IsHermitian) {ε : ℝ} (h : ‖X‖ ≤ ε) :
    X ≤ ε • (1 : Op ι) := by
  have he := IsSelfAdjoint.le_algebraMap_norm_self X hx
  rw [Algebra.algebraMap_eq_smul_one] at he
  exact he.trans (smul_le_smul_of_nonneg_right h zero_le_one)


def Close (ε : ℝ) (X Y : Op ι) := (1-ε) • Y ≤ X ∧ X ≤ (1+ε) • Y

theorem close_one {X : Op ι} (hx : X.IsHermitian) {ε : ℝ} (h : ‖X-1‖ ≤ ε) : Close ε X 1 := by
  rw [Close,sub_smul,add_smul,one_smul]
  constructor
  · apply sub_le_comm.mp
    exact herm_order (Matrix.isHermitian_one.sub hx) (by rwa [norm_sub_rev])
  · rw [add_comm]
    exact sub_le_iff_le_add.mp (herm_order (hx.sub Matrix.isHermitian_one) h)

theorem close_gram {X Y : Alg d} {P : Finset S} {δ : ℝ} (h : averageOut P (Yᴴ*Y) = 1)
    (hc : column P (X-Y) ≤ δ) : Close ((2+δ)*δ) (averageOut P (Xᴴ*X)) 1 := by
  have hy := column_one Y h
  have hx : column P X ≤ δ+1 := by
    have he := column_add (P := P) (X-Y) Y
    rw [sub_add_cancel] at he
    exact he.trans (add_le_add hc hy)
  apply close_one
  · obtain ⟨α,_,F,hg,_⟩ := column_stack (d := d) P
    rw [← hg]
    exact (Matrix.posSemidef_conjTranspose_mul_self _).isHermitian
  · have he := gram_delta (P := P) X Y
    rw [h] at he
    apply he.trans
    exact mul_le_mul (by linarith) hc (column_nonneg _ _) (by linarith [column_nonneg P X])

theorem Close.congr {X Y : Op ι} {ε : ℝ} (h : Close ε X Y) (A : Op ι) :
    Close ε (A * X * Aᴴ) (A * Y * Aᴴ) := by
  have he := And.intro (amp_mono A h.1) (amp_mono A h.2)
  simpa only [Close,Matrix.mul_smul,Matrix.smul_mul] using he

theorem relative_unit_close {X A U : Op ι} (ha : IsUnit A) (hu : U ∈ unitary (Op ι))
    {δ : ℝ} (h : ‖A⁻¹ * X - U‖ ≤ δ) : Close ((2+δ)*δ) (X*Xᴴ) (A*Aᴴ) := by
  let Y := A⁻¹ * X
  have hd := (norm_nonneg _).trans h
  have hy : ‖Y‖ ≤ 1+δ := by
    exact (norm_le_norm_sub_add Y U).trans ((add_le_add h (unitary_bound hu)).trans_eq (add_comm _ _))
  have he : Close ((2+δ)*δ) (Y*Yᴴ) 1 := by
    apply close_one (Matrix.posSemidef_self_mul_conjTranspose Y).isHermitian
    have hi := sandwich_difference hd (unitary_bound (Submonoid.one_mem (unitary (Op ι))))
      (unitary_bound hu) (show ‖Yᴴ‖ ≤ 1+δ by rwa [Matrix.l2_opNorm_conjTranspose]) h
      (show ‖Yᴴ-Uᴴ‖ ≤ δ by rw [← conjTranspose_sub,Matrix.l2_opNorm_conjTranspose]; exact h)
    simp only [mul_one,show U * Uᴴ = 1 from hu.2] at hi
    exact hi.trans_eq (by ring)
  have hA : A * Y = X := by unfold Y; rw [← mul_assoc,inv_r ha,one_mul]
  have hf := he.congr A
  rwa [← mul_assoc,hA,mul_assoc,← conjTranspose_mul,hA,mul_one] at hf

end Barrier.Thermal.Visible


