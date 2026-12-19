import Barrier.PowerDifference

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


theorem op_le_sn (hp : 0 < p) (X : Op A) : ‖X‖ ≤ sn p X := by
  obtain ⟨U,hu,he⟩ := normalize hp X
  conv_lhs => rw [he,norm_smul,Real.norm_of_nonneg (nonneg _ _)]
  exact mul_le_of_le_one_right (nonneg _ _) (hu.op hp)

theorem sn_le_op (hp : 1 < p) (X : Op A) :
    sn p X ≤ (Fintype.card A : ℝ) * ‖X‖ := by
  apply sn_lem hp
  intro Y hy
  rw [trace]
  apply (norm_sum_le _ _).trans
  have hm := (norm_mul_le X Y).trans
    (mul_le_of_le_one_right (norm_nonneg _) (hy.op (Real.HolderConjugate.conjExponent hp).symm.pos))
  simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ => (entry_le (X*Y) i i).trans hm

theorem sn_sub_le (hp : 1 < p) (X Y : Op A) :
    sn p X - sn p Y ≤ sn p (X-Y) := by
  have h := sn_add hp (X-Y) Y
  rw [sub_add_cancel] at h
  linarith

theorem sn_sub_symm (hp : 1 < p) (X Y : Op A) : sn p (X-Y) = sn p (Y-X) := by
  rw [show X-Y = (-1:ℝ) • (Y-X) by rw [neg_one_smul,neg_sub],sn_smul hp]
  simp

theorem sn_cont (hp : 1 < p) : Continuous (sn p (A := A)) := by
  refine LipschitzWith.continuous (K := (Fintype.card A : NNReal))
    (LipschitzWith.of_dist_le_mul fun X Y => ?_)
  rw [Real.dist_eq,dist_eq_norm,abs_le]
  push_cast
  exact ⟨by linarith [sn_sub_le hp Y X,sn_le_op hp (X-Y),sn_sub_symm hp X Y],
    (sn_sub_le hp X Y).trans (sn_le_op hp _)⟩

theorem closed_supported (d : Sites S) (P : Finset S) :
    IsClosed {Z : Alg d | Supported d P Z} := by
  simp only [support_iff_miss,Miss,Commute,SemiconjBy,ofPred_forall]
  exact isClosed_iInter fun x => isClosed_iInter fun hx =>
    isClosed_iInter fun i => isClosed_iInter fun j => isClosed_eq (by fun_prop) (by fun_prop)

theorem weighted_bound (hp : 0 < p) (K M : Op A) :
    ‖M‖ ≤ weighted p K M * ‖boltz (-(1/p)) K‖ := by
  have he : M = M * boltz (1/p) K * boltz (-(1/p)) K := by
    rw [Matrix.mul_assoc,boltz_cancel,Matrix.mul_one]
  conv_lhs => rw [he]
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (op_le_sn hp _) (norm_nonneg _))

theorem avoid_min (hp : 1 < p) (K : Alg d) (P : Finset S) (M : Alg d) :
    ∃ Z, Supported d Pᶜ Z ∧ weighted p K (M-Z) = avoid p K P M := by
  let r := weighted p K M * ‖boltz (-(1/p)) K‖
  let s := Metric.closedBall M r ∩ {Z : Alg d | Supported d Pᶜ Z}
  have hs : IsCompact s := (isCompact_closedBall M r).inter_right (closed_supported _ _)
  have hb (Z : Alg d) (h : weighted p K (M-Z) ≤ weighted p K M) :
      Z ∈ Metric.closedBall M r := by
    rw [Metric.mem_closedBall,dist_comm,dist_eq_norm]
    exact (weighted_bound (zero_lt_one.trans hp) K (M-Z)).trans
      (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  have ho : (0 : Alg d) ∈ s := ⟨hb 0 (by simp),zero_support _ _⟩
  have hc : Continuous (fun Z => weighted p K (M-Z)) :=
    (sn_cont hp).comp (show Continuous (fun Z => (M-Z)*boltz (1/p) K) by fun_prop)
  obtain ⟨Z,hz,hm⟩ := hs.exists_isMinOn ⟨0,ho⟩ hc.continuousOn
  refine ⟨Z,hz.2,le_antisymm ?_ (avoid_le p K P M hz.2)⟩
  refine le_csInf ⟨_,0,zero_support _ _,rfl⟩ ?_
  rintro _ ⟨T,hT,rfl⟩
  rcases le_total (weighted p K (M-T)) (weighted p K M) with h|h
  · exact hm ⟨hb T h,hT⟩
  · exact (hm ho).trans (by simpa)

end Schatten
end Barrier

