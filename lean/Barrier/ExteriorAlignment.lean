import Barrier.MeanResidual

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

open NormedSpace
variable {K L W T : Op A}

open TwoD.B
variable {d : Sites S} {P U : Finset S}

open scoped ComplexConjugate
variable {H F J : Op A} {ε : ℝ}

variable {V R D : Op A}

open MeasureTheory
variable {f g a : ℝ → Op A}


theorem continuous_avg {f : ℝ → Alg d} (hf : Continuous f) (P : Finset S) :
    Continuous fun t => averageOut P (f t) := (averageMap d P).continuous.comp hf

theorem continuous_defect (H K F : Alg d) (P : Finset S) :
    Continuous fun t => defect P H K F (cocycle H K t) := by
  have hu : Continuous (cocycle H K) := continuous_iff_continuousAt.mpr
    fun t => (cocycle_deriv _ _ t).continuousAt
  have hv := continuous_avg hu P
  exact ((continuous_avg ((continuous_const.mul hu).sub (hu.mul continuous_const)) P).sub
    (continuous_const.mul hv)).sub ((continuous_const.mul hv).sub (hv.mul continuous_const))

theorem exterior_alignment {Q : Finset S} (hq : Q ⊆ P) {H K F J : Alg d}
    (hh : H.IsHermitian) (hk : K.IsHermitian) (hf : F.IsHermitian) (hj : J.IsHermitian)
    (hf' : Supported d Pᶜ F) (hj' : Supported d Qᶜ J) (hc : Supported d P (K-J))
    {M : ℝ} (hm : ‖H-F‖ ≤ M) (hn : ‖K‖ ≤ M) (hr : ‖J‖ ≤ M)
    (he : ∀ t ∈ Icc (0:ℝ) 1, ‖cocycle H K t-averageOut P (cocycle H K t)‖ ≤ ε) :
    ∃ Z W : Alg d, Supported d Qᶜ Z ∧ Z.IsHermitian ∧ ‖W-1‖ ≤ ε ∧
      ‖H*W-W*(K+F+Z)‖ ≤ ε*(1+10*M) := by
  have := config_ne d
  let u := cocycle H K
  let v (t : ℝ) := averageOut P (u t)
  let g (t : ℝ) := u t * (defect P H K F (u t))ᴴ
  let L := averageOut P (H-F) - J
  let R := averageOut P K - J
  let a (t : ℝ) := adjust L R (v t)
  have hl : L.IsHermitian := (avg_herm P (hh.sub hf)).sub hj
  have hR : R.IsHermitian := (avg_herm P hk).sub hj
  have hs (T : Alg d) : Supported d Qᶜ (averageOut P T) :=
    support_mono (avg_support _ _) (Finset.compl_subset_compl.mpr hq)
  have hu : Continuous u := continuous_iff_continuousAt.mpr
    fun t => (cocycle_deriv _ _ t).continuousAt
  have hv : Continuous v := continuous_avg hu P
  have ha : Continuous a := continuous_const.sub ((hv.mul continuous_const).mul hv.star)
  have hg : Continuous g := hu.mul (continuous_defect H K F P).star
  have hw : Continuous (align P H K) := hu.mul hv.star
  have ht (t : ℝ) : u t ∈ unitary (Alg d) := cocycle_unitary hh hk _
  have hv' (t : ℝ) : ‖v t‖ ≤ 1 := avg_unit _ _ (ht t)
  have hε (t : ℝ) (ht' : t ∈ Icc (0:ℝ) 1) : ‖align P H K t-1‖ ≤ ε :=
    uv_close (ht t) (he t ht')
  refine ⟨timeMean a,timeMean (align P H K),mean_support ha (fun t =>
    supported_sub (supported_sub (hs _) hj') (support_prod
      (support_prod (hs _) (supported_sub (hs _) hj')) (support_adj (hs _)))),
    mean_herm ha (fun _ => adjust_herm hl hR _),mean_close hw hε,?_⟩
  have hε' := (norm_nonneg _).trans (he 0 ⟨le_rfl,zero_le_one⟩)
  have hb : ‖L‖ + ‖R‖ ≤ 4*M := by
    apply (add_le_add (norm_sub_le _ _) (norm_sub_le _ _)).trans
    linarith [(avg_norm P (H-F)).trans hm,(avg_norm P K).trans hn]
  have hi : align P H K 0 = 1 := by
    have hs' : Supported d Pᶜ (1 : Alg d) :=
      support_iff_miss.mpr fun _ _ _ _ => Commute.one_left _
    rw [align,cocycle_zero,avg_fixed hs',conjTranspose_one,Matrix.one_mul]
  apply (mean_residual hw hg ha (align_deriv hk hf P H) hi hε
    (fun t _ => (adjust_norm _ _ (hv' t)).trans hb) (N := ε*(6*M)) ?_).trans_eq
  · ring
  intro t ht'
  unfold g
  rw [defect_split hf' hc]
  apply (adjust_residual hl hR (ht t) (hv' t) (he t ht') _).trans
  apply (add_le_add (mul_le_mul_of_nonneg_left hb hε')
    (avg_error P (H-F) K (he t ht'))).trans
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (by linarith) hε'

end Schatten
end Barrier

