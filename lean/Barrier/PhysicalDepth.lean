import Barrier.PairSites

noncomputable section
open Matrix TwoD Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]

open TwoD.B Schatten
namespace Propagation
variable {d : Sites S} {F X Y R : Finset S}
variable {H K J V W U P T : Alg d}
variable {u v t p c M : ℝ}

open Filter Topology
variable {b C N τ : ℝ} {w : S → ℝ}

variable {a : Bounds} {β : ℝ} {h : Interaction d}

variable {μ : Micro} {L : ℕ} {periodic : Bool} {loc : S → Point μ L}

open SquareTrace
variable {φ : Alg d →L[ℂ] ℂ}


theorem physical_active (hl : Physical μ L periodic loc h R) :
    ActiveBound (uniformBounds μ) μ.β h :=
  ⟨fun x => ⟨fun i hi => hl.dim x (hl.live i hi),
    (hl.bounds.toBounded.1 x).2⟩,hl.bounds.toBounded.2⟩

theorem physical_distance (hl : Physical μ L periodic loc h R)
    (hX : X ⊆ R) (hx : Disjoint X F) (l : S → ℝ)
    (hn : ∀ x, 0 ≤ l x) (hz : ∀ x ∈ F ∩ R, l x = 0)
    (hs : ∀ i, ∀ x ∈ h.supp i, ∀ y ∈ h.supp i, l x ≤ l y + μ.r)
    (hd : ∀ x ∈ X, μ.r < l x)
    {G : Alg d} (hg : Supported d F G) (hG : G.IsHermitian) :
    let ρ := gibbs 1 (μ.β • energy h + G)
    let e := siteGrouping d hx
    let a := uniformBounds μ
    cmi (ρ.submatrix e e) ≤ markovScale a * Kim.distanceSum X l (markovRate a μ.r) := by
  let f (x : S) := if x ∈ R then l x else 0
  have hf : Buffer h F f μ.r := by
    refine ⟨zero_lt_one.trans_le μ.range_ge,fun x => ?_,fun x h => ?_,fun i x hi y hj => ?_⟩
    · exact ite_nonneg (hn x) le_rfl
    · by_cases hi : x ∈ R
      · exact (ite_eq_left hi).trans (hz x (Finset.mem_inter.mpr ⟨h,hi⟩))
      exact ite_eq_right hi
    simpa only [f,ite_eq_left (hl.live i hi),ite_eq_left (hl.live i hj)] using hs i x hi y hj
  have he := distance_cmi (physical_active hl) (fun x h => hl.dim x (hX h)) hf
    (fun x h => by simpa only [f,ite_eq_left (hX h)] using hd x h) hg hG hx
  rw [gibbs_reindex] at he
  apply he.trans_eq
  congr 1
  exact Finset.sum_congr rfl fun x h => by simp only [f,ite_eq_left (hX h)]

/-- The reference is at infinite distance. When the exterior contains
no physical sites, the conditional mutual information is bounded by zero. -/
theorem physical_markov (hl : Physical μ L periodic loc h R)
    (hX : X ⊆ R) (hx : Disjoint X F)
    (hd : ∀ x ∈ X, x ∉ region periodic loc (F ∩ R) μ.r)
    {G : Alg d} (hg : Supported d F G) (hG : G.IsHermitian) :
    let ρ := gibbs 1 (μ.β • energy h + G)
    let e := siteGrouping d hx
    let a := uniformBounds μ
    cmi (ρ.submatrix e e) ≤
      if (F ∩ R).Nonempty then
        markovScale a * Kim.distanceSum X (depth periodic loc (F ∩ R)) (markovRate a μ.r)
      else 0 := by
  intro ρ e a
  have hr := zero_lt_one.trans_le μ.range_ge
  split
  · next hf =>
    have hb := buffer hl.bounds (F ∩ R)
    exact physical_distance hl hX hx _ hb.nonneg hb.zero hb.step
      (fun x h => lt_of_not_ge (fun e => hd x h ((depth_region hf periodic loc hr.le).mp e))) hg hG
  next hf =>
    let c := markovRate a μ.r
    have hc : 0 < c := (markov_pos a hr).2
    have ht : Tendsto (fun t : ℝ => markovScale a * (X.card * Real.exp (-c*t)))
        atTop (𝓝 0) := by
      have he := Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.atTop_mul_const hc)
      simpa only [Function.comp_def,id_eq,neg_mul,mul_comm c,mul_zero] using
        (he.const_mul (X.card:ℝ)).const_mul (markovScale a)
    apply ge_of_tendsto ht
    filter_upwards [eventually_gt_atTop μ.r] with t ht
    have he := physical_distance hl hX hx (fun _ => t) (fun _ => hr.le.trans ht.le)
      (fun x h => (hf ⟨x,h⟩).elim) (fun _ _ _ _ _ => le_add_of_nonneg_right hr.le)
      (fun _ _ => ht) hg hG
    simpa only [Kim.distanceSum,Finset.sum_const,nsmul_eq_mul] using he

end Propagation
end Barrier

