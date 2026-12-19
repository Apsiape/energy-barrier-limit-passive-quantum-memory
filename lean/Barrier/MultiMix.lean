import Barrier.MultiMajorant
noncomputable section
open Matrix TwoD TwoD.B Set MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier.Multi
open SquareTrace Schatten
set_option linter.unusedSectionVars false
variable {A B D : Type} [Fintype A] [Fintype B] [Fintype D]
  [DecidableEq A] [DecidableEq B] [DecidableEq D]
variable {ρ σ τ X Y T U V : Op A} {a b c u v s t p q r : ℝ}
variable {f g : ℝ → Op A}

def blend (σ T : Op A) := (1-(trace T).re) • σ + T

structure Cover (σ T : Op A) (c : ℝ) : Prop where
  density : State T
  close : traceNorm (T-σ) ≤ 2*c
  covers : σ ≤ (1+2*c) • T
  lower : (1/2:ℝ) • σ ≤ T

theorem blend_state (h : State σ) (ht : 0 ≤ T) (hs : (trace T).re ≤ 1) : State (blend σ T) := by
  have hp := ht.posSemidef
  refine ⟨(h.1.smul (sub_nonneg.mpr hs)).add hp,?_⟩
  have he : ((trace T).re:ℂ) = trace T :=
    Complex.ext rfl (Complex.nonneg_iff.mp hp.trace_nonneg).2
  rw [blend,trace_add,trace_smul,h.2,Complex.real_smul,Complex.ofReal_sub,he]
  simp

theorem blend_ge (h : State σ) (hs : (trace T).re ≤ 1) : T ≤ blend σ T :=
  le_add_of_nonneg_left (smul_nonneg (sub_nonneg.mpr hs) h.1.nonneg)

theorem blend_close (h : State σ) (ht : 0 ≤ T) :
    traceNorm (blend σ T-σ) ≤ 2*(trace T).re := by
  have := h.inhabited
  have hn := (Complex.nonneg_iff.mp ht.posSemidef.trace_nonneg).1
  have he : blend σ T-σ = T-(trace T).re • σ := by
    rw [blend,sub_smul,one_smul]
    abel
  rw [he,sub_eq_add_neg]
  apply (trace_triangle _ _).trans
  have hx (A : Op A) : traceNorm (-A) = traceNorm A := by simp [traceNorm]
  rw [hx,trace_scale _ hn,traceNorm_psd h.1,traceNorm_psd ht.posSemidef,h.2]
  simp
  linarith

theorem blend_cover (h : State σ) (ht : 0 ≤ T) (hb : (trace T).re ≤ c) (hc : c ≤ 1/2) :
    Cover σ (blend σ T) c := by
  have hn := (Complex.nonneg_iff.mp ht.posSemidef.trace_nonneg).1.trans hb
  have he : (1-c) • σ ≤ blend σ T :=
    (smul_le_smul_of_nonneg_right (sub_le_sub_left hb 1) h.1.nonneg).trans
      (le_add_of_nonneg_right ht)
  refine ⟨blend_state h ht (by linarith),(blend_close h ht).trans (by linarith),?_,
    (smul_le_smul_of_nonneg_right (by linarith) h.1.nonneg).trans he⟩
  apply le_trans _ (smul_le_smul_of_nonneg_left he (by positivity : 0 ≤ 1+2*c))
  rw [smul_smul]
  exact (one_smul ℝ σ).symm.le.trans
    (smul_le_smul_of_nonneg_right (by nlinarith) h.1.nonneg)

end Barrier.Multi


