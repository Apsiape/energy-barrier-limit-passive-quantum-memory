import Barrier.ExteriorAlignment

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


open TwoD.B
variable {d : Sites S} {P U : Finset S}

variable {μ : Micro} {L : ℕ} {periodic : Bool} {loc : S → Point μ L}
variable {h : Interaction d} {Q I : Finset S} {w s v : ℝ}


theorem gibbs_faithful [Nonempty A] {K : Op A} (hk : K.IsHermitian) :
    State (gibbs 1 K) ∧ IsStrictlyPositive (gibbs 1 K) := by
  rw [← thermal_gibbs]
  exact ⟨exp_state hk.neg,(exp_strict hk.neg).smul (inv_pos.mpr (weight_pos hk.neg))⟩

/-- No inverse powers of the averaged evolution are needed, even for large errors. -/
theorem exterior_gibbs (hq : Q ⊆ I) {B K F J : Alg d} {m : ℕ} (hb : IsStrictlyPositive B)
    (hρ : State (B^m)) (hk : K.IsHermitian) (hf : F.IsHermitian) (hj : J.IsHermitian)
    (hf' : Supported d Iᶜ F) (hj' : Supported d Qᶜ J) (hc : Supported d I (K-J))
    {M ε : ℝ} (hm : ‖-CFC.log B-F‖ ≤ M) (hn : ‖K‖ ≤ M) (hr : ‖J‖ ≤ M)
    (he : ∀ t ∈ Icc (0:ℝ) 1,
      ‖cocycle (-CFC.log B) K t-averageOut I (cocycle (-CFC.log B) K t)‖ ≤ ε) :
    ∃ V : Alg d, Supported d Qᶜ V ∧ V.IsHermitian ∧
      traceNorm (B^m - gibbs 1 ((m:ℝ) • K + V)) ≤
        2*((m:ℝ)*(1+10*M)+2)*ε := by
  have := config_ne d
  obtain ⟨Z,W,hz,hZ,hw,hw'⟩ := exterior_alignment hq (log_herm B).neg hk hf hj hf' hj' hc
    hm hn hr he
  refine ⟨(m:ℝ) • (F+Z),support_scalar (support_add
      (support_mono hf' (Finset.compl_subset_compl.mpr hq)) hz) _,
      (hf.add hZ).smul (by simp [IsSelfAdjoint]),?_⟩
  rw [← smul_add,← add_assoc]
  apply (thermal_patch hb hρ ((hk.add hf).add hZ) W).trans
  apply (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left hw' (Nat.cast_nonneg m))
    (mul_le_mul_of_nonneg_left hw (by norm_num : (0:ℝ) ≤ 2))) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
  ring

theorem region_trans {u : ℝ} (hx : I ⊆ region periodic loc Q w) :
    region periodic loc I u ⊆ region periodic loc Q (w+u) := by
  intro x h
  obtain ⟨y,hy,hxy⟩ := mem_region.mp h
  obtain ⟨z,hz,hyz⟩ := mem_region.mp (hx hy)
  refine mem_region.mpr ⟨z,hz,fun k => ?_⟩
  apply le_trans _ (add_le_add (hyz k) (hxy k))
  exact_mod_cast axis_tri periodic (loc z k) (loc y k) (loc x k)

theorem omitted_support {R : Finset S} (hl : Physical μ L periodic loc h R)
    (hu : region periodic loc Q μ.r ∩ R ⊆ U) :
    Supported d Qᶜ (centered h μ.β U - μ.β • energy h) := by
  rw [centered,sub_right_comm]
  refine supported_sub ?_ (support_mono (inside_support _ _ _) (Finset.empty_subset _))
  rw [inside_eq,energy,Finset.smul_sum,← Finset.sum_sub_distrib,support_iff_miss]
  intro x hx a b
  have hx' : x ∈ Q := by simpa using hx
  show _ * _ = _ * _
  rw [Matrix.sum_mul,Matrix.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split
  · simp
  · next hi =>
    have hxi : x ∉ h.supp i := fun e => hi fun y hy =>
      hu (Finset.mem_inter.mpr ⟨mem_region.mpr ⟨x,hx', (hl.bounds.2.2 i).2 x e y hy⟩,hl.live i hy⟩)
    rw [zero_sub]
    exact (((support_iff_miss.mp (h.localTerm i) x hxi a b).smul_left μ.β).neg_left).eq

end Schatten
end Barrier

