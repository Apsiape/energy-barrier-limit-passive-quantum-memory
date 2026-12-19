import Barrier.TestError

/-! The analytic dual family of the strip interpolation in Lemma 4.4: from a norming dual
U·diag(a)·V of the Schatten q-norm (Σ aᵢ^q ≤ 1), the family U·diag(aᵢ^{q(1-w)})·V equals the dual
at w = 1 - 1/q, is an atom of the trace class on Re w = 0 and of the Hilbert–Schmidt class on
Re w = 1/2, and has entire entries. -/

noncomputable section
open Matrix TwoD
open scoped Matrix.Norms.L2Operator ComplexOrder
namespace Barrier.Schatten
set_option linter.unusedSectionVars false

variable {A : Type} [Fintype A] [DecidableEq A]

theorem strand_norm_re {a θ : ℝ} (ha : 0 ≤ a) (ht : 0 < θ) (z : ℂ) (hz : 0 < z.re) :
    ‖strand a θ z‖ = a ^ (z.re / θ) := by
  unfold strand
  split
  · next h => rw [h, norm_zero, Real.zero_rpow (by positivity)]
  · next h =>
    rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero, Real.rpow_def_of_pos (ha.lt_of_ne (Ne.symm h))]
    congr 1
    ring

/-- The analytic dual family. -/
def dualFam (U V : Op A) (a : A → ℝ) (q : ℝ) (w : ℂ) : Op A :=
  U * diagonal (fun i => strand (a i) (1/q) (1 - w)) * V

theorem dualFam_at {U V : Op A} {a : A → ℝ} (ha : ∀ i, 0 ≤ a i) {q : ℝ} (hq : 0 < q) :
    dualFam U V a q ((1 - 1/q : ℝ) : ℂ) = U * SquareTrace.realDiag a * V := by
  unfold dualFam
  have e : (1 : ℂ) - ((1 - 1/q : ℝ) : ℂ) = ((1/q : ℝ) : ℂ) := by push_cast; ring
  rw [e]
  simp only [strand_at (ha _) (by positivity : (0:ℝ) < 1/q)]
  rfl

theorem dualFam_atom {U V : Op A} {a : A → ℝ} (hu : ‖U‖ ≤ 1) (hv : ‖V‖ ≤ 1)
    (ha : ∀ i, 0 ≤ a i) {q : ℝ} (hq : 0 < q) (hs : ∑ i, a i ^ q ≤ 1) {r : ℝ} (hr : 0 < r)
    {w : ℂ} (hw : (1 - w).re * r = 1) : Atom r (dualFam U V a q w) := by
  have hz : 0 < (1 - w).re := by
    by_contra h
    replace h := not_lt.mp h
    nlinarith
  have hd : Atom r (diagonal (fun i => strand (a i) (1/q) (1 - w))) := by
    apply complex_diag_atom
    refine le_trans (le_of_eq ?_) hs
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [strand_norm_re (ha i) (by positivity) _ hz, ← Real.rpow_mul (ha i)]
    congr 1
    rw [show (1 - w).re / (1/q) * r = q * ((1 - w).re * r) by field_simp, hw, mul_one]
  exact (hd.left hu).right hv

/-- On the left edge the dual family is a trace-class atom. -/
theorem dual_left {U V : Op A} {a : A → ℝ} (hu : ‖U‖ ≤ 1) (hv : ‖V‖ ≤ 1)
    (ha : ∀ i, 0 ≤ a i) {q : ℝ} (hq : 0 < q) (hs : ∑ i, a i ^ q ≤ 1) {w : ℂ} (hw : w.re = 0)
    (Z : Op A) : ‖trace (Z * dualFam U V a q w)‖ ≤ ‖Z‖ :=
  trace_endpoint (dualFam_atom hu hv ha hq hs one_pos (by simp [hw])) Z

/-- On the middle line the dual family is a Hilbert–Schmidt atom. -/
theorem dual_mid {U V : Op A} {a : A → ℝ} (hu : ‖U‖ ≤ 1) (hv : ‖V‖ ≤ 1)
    (ha : ∀ i, 0 ≤ a i) {q : ℝ} (hq : 0 < q) (hsum : ∑ i, a i ^ q ≤ 1) {w : ℂ}
    (hw : w.re = 1/2) (Z : Op A) : ‖trace (Z * dualFam U V a q w)‖ ≤ hs Z := by
  have hat := dualFam_atom hu hv ha hq hsum two_pos (w := w) (by simp [hw]; norm_num)
  exact (Kim.cs Z _).trans (mul_le_of_le_one_right (Example.hs_nn Z) (hs_endpoint hat))

theorem dualFam_entry (U V : Op A) (a : A → ℝ) (q : ℝ) : EntryDiff (dualFam U V a q) := by
  have hd : EntryDiff (fun w : ℂ => diagonal (fun i => strand (a i) (1/q) (1 - w))) := by
    intro i j
    simp only [diagonal_apply, strand]
    split_ifs <;> fun_prop
  exact ((EntryDiff.const U).mul hd).mul (EntryDiff.const V)

end Barrier.Schatten
