import Barrier.PathAnalytic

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

open Complex.HadamardThreeLines
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

open scoped ComplexConjugate
open TwoD.B
variable {d : Sites S} {P U : Finset S} {s : ℝ}


theorem cKick_deriv (K X : Op A) (z : ℂ) :
    HasDerivAt (fun w => cKick K w X) (cKick K z (bracket K X)) z := by
  have hL : HasDerivAt (flow K) (flow K z * K) z := hasDerivAt_exp_smul_const _ _
  have hR : HasDerivAt (fun w => flow K (-w)) (-(K * flow K (-z))) z := by
    simpa [Function.comp_def,flow] using
      (hasDerivAt_exp_smul_const' K (-z)).scomp z (hasDerivAt_id' z).neg
  convert! (hL.mul_const X).mul hR using 1
  simp only [cKick,bracket,Matrix.mul_add,Matrix.add_mul,Matrix.mul_assoc,Matrix.mul_neg,Matrix.neg_mul,
    sub_eq_add_neg]

theorem imaginary_lipschitz {f : ℂ → Op A} (hd : Differentiable ℂ f)
    {C : ℝ} (hb : ∀ u : ℂ, u.re = 0 → ‖deriv f u‖ ≤ C)
    {z w : ℂ} (hz : z.re = 0) (hw : w.re = 0) : ‖f z-f w‖ ≤ C*‖z-w‖ := by
  have hc : Convex ℝ {z : ℂ | z.re = 0} := by
    intro x hx y hy a b _ _ _
    change (a • x + b • y).re = 0
    simp [show x.re = 0 from hx,show y.re = 0 from hy]

  have hx : w ∈ {z : ℂ | z.re = 0} := hw
  have hy : z ∈ {z : ℂ | z.re = 0} := hz
  exact hc.norm_image_sub_le_of_norm_deriv_le (fun u _ => hd u) hb hx hy

theorem cKick_delta [Nonempty A] {K : Op A} (hk : K.IsHermitian) (X : Op A)
    {z w : ℂ} (hz : z.re = 0) (hw : w.re = 0) :
    ‖cKick K z X - cKick K w X‖ ≤ ‖bracket K X‖ * ‖z-w‖ := by
  refine imaginary_lipschitz (fun u => (cKick_deriv K X u).differentiableAt) ?_ hz hw
  intro u hu
  rw [(cKick_deriv K X u).deriv]
  exact cKick_le hk hu _

theorem cKick_lip [Nonempty A] {K F X Y : Op A} (hk : K.IsHermitian) (hf : Commute F Y)
    {z w : ℂ} (hz : z.re = 0) (hw : w.re = 0) :
    ‖cKick K z X - cKick K w Y‖ ≤ ‖X-Y‖ + 2*‖K-F‖*‖Y‖*‖z-w‖ := by
  have he : bracket K Y = bracket (K-F) Y := by
    rw [bracket,bracket,Matrix.mul_sub,Matrix.sub_mul,hf.eq]
    abel
  apply (norm_sub_le_norm_sub_add_norm_sub _ (cKick K z Y) _).trans
  apply add_le_add
  · rw [show cKick K z X - cKick K z Y = cKick K z (X-Y) by
      rw [cKick,cKick,cKick,Matrix.mul_sub,Matrix.sub_mul]]
    exact cKick_le hk hz _
  apply (cKick_delta hk _ hz hw).trans
  rw [he]
  exact mul_le_mul_of_nonneg_right (bracket_norm _ _) (norm_nonneg _)

theorem cKick_flip (K : Op A) (z w : ℂ) (X : Op A) :
    cKick K z (cKick K w X) = cKick K w (cKick K z X) := by
  rw [cKick_pair,add_comm,← cKick_pair]

theorem near_factor {D R X : Op A} (K : Op A) (s : ℝ)
    (hc : Commute D R) (hx : Commute R X) (z : ℂ) :
    cKick K s (cKick D ((2*z-1)*s) X) =
      ratioFlow K (D+R) s * cKick D (2*z*s) X * ratioFlow (D+R) K s := by
  have he : Commute R (cKick D (2*z*s) X) :=
    (((hc.smul_left _).exp_left.symm).mul_right hx).mul_right (hc.smul_left _).exp_left.symm
  have ht : cKick D ((2*z-1)*s) X = cKick (D+R) (↑(-s)) (cKick D (2*z*s) X) := by
    rw [cKick_detach hc he,cKick_pair,Complex.ofReal_neg]
    congr 1
    ring
  rw [ht,cKick_real,cKick_real,kick,kick,ratioFlow,ratioFlow,neg_neg]
  simp only [Matrix.mul_assoc]

end Schatten
end Barrier

