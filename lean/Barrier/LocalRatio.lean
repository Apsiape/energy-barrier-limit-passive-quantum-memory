import Barrier.LocalNested

/- Port of LaneB/Partition from the released square-tori Lean project,
DOI 10.5281/zenodo.25365332. The proofs use arbitrary finite site sets. -/
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

open NormedSpace

def ratioFlow (K D : Op ι) (t : ℝ) := boltz (-t) K * boltz t D

theorem ratioFlow_deriv (K D : Op ι) (x : ℝ) :
    HasDerivAt (ratioFlow K D) (kick K x (K-D) * ratioFlow K D x) x := by
  have he : boltz x K * boltz (-x) K = 1 := by
    rw [← boltz_add,add_neg_cancel]; simp [boltz, exp_zero]
  have hl : HasDerivAt (fun s : ℝ => boltz (-s) K) (boltz (-x) K * K) x := by
    simpa only [boltz,neg_neg] using hasDerivAt_exp_smul_const K x
  have hr : HasDerivAt (fun s : ℝ => boltz s D) (-(D * boltz x D)) x := by
    simpa [Function.comp_def,boltz] using
      (hasDerivAt_exp_smul_const' D (-x)).scomp x (hasDerivAt_id' x).neg
  convert! hl.mul hr using 1
  rw [kick,ratioFlow,mul_assoc,← mul_assoc (boltz x K),he,one_mul,mul_sub,sub_mul,
    mul_neg,sub_eq_add_neg,mul_assoc _ D]

theorem ratioFlow_bound [Nonempty ι] {K D : Op ι} {s v : ℝ} (hs : 0 ≤ s)
    (h : ∀ t ∈ Set.Icc 0 s, ‖kick K t (K-D)‖ ≤ v) :
    ‖ratioFlow K D s‖ ≤ Real.exp (v*s) := by
  have hc : Continuous (ratioFlow K D) :=
    continuous_iff_continuousAt.mpr fun _ => (ratioFlow_deriv _ _ _).continuousAt
  have hz : ‖ratioFlow K D 0‖ ≤ 1 := by simp [ratioFlow,boltz,exp_zero]
  have he := norm_le_gronwallBound_of_norm_deriv_right_le (a := 0) (b := s)
    (K := v) (ε := 0) hc.continuousOn
    (fun x _ => (ratioFlow_deriv K D x).hasDerivWithinAt) hz
    (fun x hx => by
      rw [add_zero]
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (h x ⟨hx.1,hx.2.le⟩) (norm_nonneg _)))
    s ⟨hs,le_rfl⟩
  simpa only [gronwallBound_ε0,one_mul,sub_zero] using he

end TwoD.B


