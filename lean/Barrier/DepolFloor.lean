import Barrier.DepolHS
import Barrier.TimeForm

noncomputable section
open Matrix TwoD MeasureTheory Set Filter
open scoped Matrix.Norms.L2Operator Classical ComplexOrder MatrixOrder
namespace Barrier.Example
set_option linter.unusedSectionVars false
variable {ι S : Type} [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S]

variable {d : Sites S}

theorem zero_kms (β : ℝ) (X Y : Op ι) :
    (kms (G β 0) X Y).re =
      (Real.sqrt (partition β (0 : Op ι)))⁻¹ ^ 2 * (trace (Xᴴ * Y)).re := by
  have hz (t : ℝ) : boltz t (0 : Op ι) = 1 := by simp [boltz,NormedSpace.exp_zero]
  simp only [kms,G,hz,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,
    trace_smul, Complex.real_smul,Complex.re_ofReal_mul,sq,mul_assoc]

theorem zero_stationary (hn : Fintype.card ι = 2) (β : ℝ) :
    GibbsStationary β 0 (depol ι) := by
  intro X
  simp [gibbs,boltz,NormedSpace.exp_zero,depol_apply,reset_trace hn]

theorem centered (hn : Fintype.card ι = 2) (X : Op ι) :
    -(trace (Xᴴ * depol ι X)).re = hsSq (depol ι X) := by
  have he : trace (depol ι X) = 0 := by rw [depol_apply,trace_sub,reset_trace hn,sub_self]
  have ht : trace ((reset ι X)ᴴ * depol ι X) = 0 := by
    rw [reset_apply,conjTranspose_smul,conjTranspose_one,Matrix.smul_mul,Matrix.one_mul,
      trace_smul,he,smul_zero]
  have hm : (depol ι X)ᴴ = (reset ι X)ᴴ - Xᴴ := conjTranspose_sub _ _
  rw [hsSq,hm,Matrix.sub_mul,trace_sub,ht,zero_sub,Complex.neg_re]

theorem centered_comm (A X : Op ι) :
    hsSq (bracket A X) ≤ (2 * ‖A‖)^2 * hsSq (depol ι X) := by
  have he : bracket A (depol ι X) = -bracket A X := by
    rw [bracket,bracket,depol_apply,Matrix.mul_sub,Matrix.sub_mul,reset_apply,Matrix.mul_smul,
      Matrix.smul_mul,Matrix.one_mul,Matrix.mul_one]
    abel
  have hc := comm_bound A (depol ι X)
  rwa [he,hsSq,conjTranspose_neg,neg_mul_neg] at hc

def price (F : Tests d) : ℝ :=
  1 + ∑ x, ∑ j, (2 * ‖letter F x j‖)^2

theorem price_pos (F : Tests d) : 0 < price F := by
  unfold price
  positivity

def timeBath {a : ℝ} (ha : 0 < a) (F : Tests d) : Bath :=
  ⟨.time a ha, (price F)⁻¹,inv_pos.mpr (price_pos F)⟩

theorem depol_bound (hn : Fintype.card (Config d) = 2) {a β : ℝ} (ha : 0 < a)
    (hb : 0 < β) (F : Tests d) (X : Alg d) :
    (price F)⁻¹ * dissipation (.time a ha) β 0 F X ≤
      -(kms (G β 0) X (depol (Config d) X)).re := by
  rw [(Nontriviality S d F β a hb ha).2,inv_mul_le_iff₀ (price_pos F),zero_kms,
    ← mul_neg,centered hn]
  let c := (Real.sqrt (partition β (0 : Alg d)))⁻¹ ^ 2
  let Z := depol (Config d) X
  have hc : 0 ≤ c := sq_nonneg _
  have hz : 0 ≤ c * hsSq Z := mul_nonneg hc (hsSq_nonneg _)
  have hsum : (∑ x, ∑ j, (kms (G β (0 : Alg d)) (bracket (letter F x j) X)
      (bracket (letter F x j) X)).re) ≤ price F * (c * hsSq Z) := by
    rw [price,add_mul,one_mul]
    apply le_add_of_nonneg_of_le hz
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro x _
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j _
    rw [zero_kms,mul_left_comm ((2 * ‖letter F x j‖)^2)]
    exact mul_le_mul_of_nonneg_left (centered_comm _ _) hc
  exact (mul_le_mul_of_nonneg_left hsum (by norm_num : (0:ℝ) ≤ 1/2)).trans
    (mul_le_of_le_one_left (mul_nonneg (price_pos F).le hz) (by norm_num))

def idRotation (H : Op ι) : Rotations H :=
  ⟨rotation H 0,subset_closure (Set.mem_range_self 0)⟩

theorem idRotation_apply (H X : Op ι) : rotMap (idRotation H) X = X := by
  change NormedSpace.exp ((Complex.I * (0 : ℝ)) • H) * X *
    NormedSpace.exp ((-(Complex.I * (0 : ℝ))) • H) = X
  simp [NormedSpace.exp_zero]

theorem depol_floor (hn : Fintype.card (Config d) = 2) {a β : ℝ} (ha : 0 < a)
    (hb : 0 < β) (F : Tests d) :
    Dominates (timeBath ha F) β 0 F (depol (Config d)) := by
  refine ⟨Measure.dirac (idRotation _),inferInstance,fun X => ⟨integrable_dirac (by simp),?_⟩⟩
  rw [integral_dirac,idRotation_apply]
  exact depol_bound hn ha hb F X

end Barrier.Example


