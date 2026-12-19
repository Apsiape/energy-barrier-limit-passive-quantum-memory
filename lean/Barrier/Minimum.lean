import Barrier.Blocks
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

noncomputable section
open Matrix TwoD
open scoped Classical ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B E : Type} [Fintype A] [Fintype B] [Fintype E]
  [DecidableEq A] [DecidableEq B] [DecidableEq E]

def effectLists (E : Type) [Fintype E] [DecidableEq E] (n : ℕ) : Set (Fin n → Op E) :=
  {M | (∀ i, 0 ≤ M i) ∧ ∑ i, M i = 1}

theorem compact_effectLists (E : Type) [Fintype E] [DecidableEq E] (n : ℕ) :
    IsCompact (effectLists E n) := by
  have hp : IsClosed {M : Fin n → Op E | ∀ i, 0 ≤ M i} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter (fun i => isClosed_le continuous_const (continuous_apply i))
  have he : IsClosed {M : Fin n → Op E | ∑ i, M i = 1} :=
    isClosed_eq (by fun_prop) continuous_const
  have hc : IsClosed (effectLists E n) := hp.inter he
  have hb := isCompact_univ_pi (fun _ : Fin n => isCompact_closedBall (0 : Op E) ‖(1 : Op E)‖)
  refine hb.of_isClosed_subset hc ?_
  intro M h i _
  rw [Metric.mem_closedBall, dist_zero_right]
  exact CStarAlgebra.norm_le_norm_of_le_of_nonneg
    ((Finset.single_le_sum (f := M) (fun j _ => h.1 j) (Finset.mem_univ i)).trans_eq h.2)
    (h.1 i)

def rawObserve (ρ : Op (A × B × E)) {n : ℕ} (M : Fin n → Op E) : Op (A × Fin n × B) :=
  Matrix.of fun i j => if i.2.1 = j.2.1 then
    branch ρ (M i.2.1) (i.1,i.2.2) (j.1,j.2.2) else 0

theorem rawObserve_continuous (ρ : Op (A × B × E)) (n : ℕ) :
    Continuous (fun M : Fin n → Op E => rawObserve ρ M) := by
  apply continuous_matrix
  intro i j
  simp only [rawObserve, of_apply]
  split
  · simp only [branch, of_apply]
    fun_prop
  · exact continuous_const

theorem cmi_continuousOn : ContinuousOn (cmi (A := A) (S := E) (B := B)) {ρ | State ρ} := by
  have hL : Continuous (leftTwo (A := A) (S := E) (B := B)) := by
    apply continuous_matrix
    intro i j
    simp only [leftTwo, dropR, of_apply, submatrix_apply]
    fun_prop
  have hR : Continuous (dropL (A := A) (B := E × B)) := by
    apply continuous_matrix
    intro i j
    simp only [dropL, of_apply]
    fun_prop
  have hS : Continuous (fun ρ : Op (A × E × B) => dropR (dropL ρ)) := by
    apply continuous_matrix
    intro i j
    simp only [dropR, dropL, of_apply]
    fun_prop
  exact (((H_continuousOn.comp hL.continuousOn (fun _ h => State.pair h)).add
    (H_continuousOn.comp hR.continuousOn (fun _ h => State.right h))).sub
    H_continuousOn).sub (H_continuousOn.comp hS.continuousOn (fun _ h => (State.right h).left))

theorem compact_scores {ρ : Op (A × B × E)} (h : State ρ) (n : ℕ) :
    IsCompact ((fun M : Fin n → Op E => cmi (rawObserve ρ M)) '' effectLists E n) := by
  apply (compact_effectLists E n).image_of_continuousOn
  apply cmi_continuousOn.comp (rawObserve_continuous ρ n).continuousOn
  exact fun M hM => h.observed ⟨n,M,fun i => (hM.1 i).posSemidef,hM.2⟩

/-- Carathéodory in the space of effects with one extra coordinate for the score.
Scale each retained effect along its ray. This also works for zero effects. -/
theorem compress_score {ρ : Op (A × B × E)} (h : State ρ) (P : POVM E) :
    ∃ Q : POVM E, Q.count ≤ Module.finrank ℝ (Op E × ℝ) + 1 ∧
      cmi (observe Q ρ) = cmi (observe P ρ) := by
  let n := P.count
  by_cases hn : n = 0
  · exact ⟨P, by change n ≤ _; simp [hn], rfl⟩
  have hp : 0 < (n : ℝ) := by positivity
  let X (i : Fin P.count) := (P.effect i, contribution (branch ρ (P.effect i)))
  let y := ∑ i, (n : ℝ)⁻¹ • X i
  have hy : y ∈ convexHull ℝ (Set.range X) := by
    refine mem_convexHull_of_exists_fintype (fun _ => (n : ℝ)⁻¹) X (fun _ => by positivity)
      ?_ (fun _ => Set.mem_range_self _) rfl
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ hp.ne'
  have hy' : (n : ℝ) • y = ((1 : Op E), cmi (observe P ρ)) := by
    unfold y
    rw [← Finset.smul_sum, smul_inv_smul₀ hp.ne']
    apply Prod.ext
    · rw [Prod.fst_sum]
      exact P.complete
    · rw [Prod.snd_sum]
      exact (measured_sum h P).symm
  obtain ⟨ι,_,z,w,hz,hi,hw,_,hs⟩ := eq_pos_convex_span_of_mem_convexHull hy
  choose k hk using (fun i => hz (Set.mem_range_self i))
  let e := (Fintype.equivFin ι).symm
  let a (i : ι) := (n : ℝ)*w i
  have he : (∑ i, a i • X (k i)) = ((1 : Op E), cmi (observe P ρ)) := by
    rw [← hy', ← hs, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hk, smul_smul]
  let F (i : Fin (Fintype.card ι)) := a (e i) • P.effect (k (e i))
  have htot : ∑ i, F i = 1 := by
    have h1 := congrArg Prod.fst he
    rw [Prod.fst_sum] at h1
    exact (Equiv.sum_comp e (fun i => a i • P.effect (k i))).trans h1
  let Q : POVM E := ⟨_,F,fun i => (P.pos _).smul (mul_pos hp (hw (e i))).le,htot⟩
  refine ⟨Q, hi.card_le_finrank_succ.trans
    (Nat.add_le_add_right (Submodule.finrank_le _) 1),?_⟩
  have h2 := congrArg Prod.snd he
  rw [Prod.snd_sum] at h2
  rw [measured_sum h Q]
  refine Eq.trans ?_ ((Equiv.sum_comp e (fun i => a i * contribution (branch ρ (P.effect (k i))))).trans h2)
  refine Finset.sum_congr rfl fun i _ => ?_
  change contribution (branch ρ (a (e i) • P.effect (k (e i)))) = _
  rw [branch_smul, contribution_smul (branch_psd h P _)]


theorem measurement_minimum {ρ : Op (A × B × E)} (h : State ρ) :
    ∃ P : POVM E, IsLeast (Set.range fun Q : POVM E => cmi (observe Q ρ))
      (cmi (observe P ρ)) := by
  let s := Set.range fun Q : POVM E => cmi (observe Q ρ)
  let d := Module.finrank ℝ (Op E × ℝ)
  have he : s = ⋃ n : Fin (d+2), (fun M : Fin n.val → Op E => cmi (rawObserve ρ M)) ''
      effectLists E n.val := by
    ext y
    constructor
    · rintro ⟨P,rfl⟩
      obtain ⟨Q,hQ,hval⟩ := compress_score h P
      exact Set.mem_iUnion.mpr ⟨⟨Q.count,Nat.lt_succ_of_le hQ⟩,
        Q.effect,⟨fun i => (Q.pos i).nonneg,Q.complete⟩,hval⟩
    · intro hy
      obtain ⟨n,M,hM,rfl⟩ := Set.mem_iUnion.mp hy
      exact ⟨⟨n.val,M,fun i => (hM.1 i).posSemidef,hM.2⟩,rfl⟩
  have hc : IsCompact s := by
    rw [he]
    exact isCompact_iUnion fun _ => compact_scores h _
  let P : POVM E := ⟨1,fun _ => 1,fun _ => Matrix.PosSemidef.one, by simp⟩
  have hm := hc.isLeast_sInf (show s.Nonempty from ⟨_,P,rfl⟩)
  obtain ⟨Q,hQ⟩ := hm.1
  refine ⟨Q,?_⟩
  change cmi (observe Q ρ) = sInf s at hQ
  rw [hQ]
  exact hm

theorem oneCopy_minimum {M S U : Type} [Fintype M] [Fintype S] [Fintype U]
    [DecidableEq M] [DecidableEq S] [DecidableEq U] {ψ : Op (A × M × S × U × B)}
    (h : State ψ) : ∃ y : ℝ, IsLeast (oneCopyValues ψ) y := by
  obtain ⟨P,hp⟩ := measurement_minimum h.outer.outer
  exact ⟨_,hp⟩

theorem theoremE_of_witness
    (witness : ∃ C : ℝ, 0 < C ∧
      ∀ (A M S U B : Type) [Fintype A] [Fintype M] [Fintype S] [Fintype U] [Fintype B]
        [DecidableEq A] [DecidableEq M] [DecidableEq S] [DecidableEq U] [DecidableEq B]
        (ψ : Op (A × M × S × U × B)), Pure ψ →
      ∃ P : POVM B, cmi (observe P (ends (ends ψ))) ≤
        2 * EC (ends ψ) + C * (1 + Real.log (Fintype.card (A × M × S))) *
          cmi (amsu ψ) ^ (1/8 : ℝ)) :
    TheoremE_statement := by
  obtain ⟨C,hC,h⟩ := witness
  refine ⟨C,hC,?_⟩
  intro A M S U B _ _ _ _ _ _ _ _ _ _ ψ hψ
  obtain ⟨P,hp⟩ := h A M S U B ψ hψ
  obtain ⟨y,hy⟩ := oneCopy_minimum hψ.1
  exact ⟨y,hy,(hy.2 ⟨P,rfl⟩).trans hp⟩

end Barrier
