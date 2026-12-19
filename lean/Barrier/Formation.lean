import Barrier.Isometry
import Barrier.Hull
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity

noncomputable section
open Matrix TwoD
open scoped Classical ComplexOrder Matrix.Norms.L2Operator InnerProductSpace
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

theorem State.spectrum_subset {ρ : Op A} (h : State ρ) :
    spectrum ℝ ρ ⊆ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨hh,hp,ht⟩ := h.density
  rw [hh.spectrum_real_eq_range_eigenvalues]
  rintro _ ⟨i,rfl⟩
  have hn := Houghton.eig_nonneg_of_psd hh hp
  exact ⟨hn i, (Finset.single_le_sum (f := hh.eigenvalues) (fun j _ => hn j)
    (Finset.mem_univ i)).trans_eq (Houghton.sum_eig_of_trace hh ht)⟩

theorem H_continuousOn : ContinuousOn (H (A := A)) {ρ | State ρ} := by
  have hc : ContinuousOn (fun ρ : Op A => cfc Real.negMulLog ρ) {ρ | State ρ} :=
    ContinuousOn.cfc' isCompact_Icc Real.negMulLog continuousOn_id
      (fun _ h => State.spectrum_subset h) (fun _ h => (show State _ from h).1.isHermitian)
      Real.continuous_negMulLog.continuousOn
  have ht : Continuous (fun X : Op A => (trace X).re) := by
    simp only [trace, diag_apply]
    fun_prop
  exact (ht.comp_continuousOn hc).congr (fun _ h => H_trace (show State _ from h).1.isHermitian)

theorem compact_pure : IsCompact {ρ : Op A | Pure ρ} := by
  let P (v : EuclideanSpace ℂ A) := vecMulVec (WithLp.ofLp v) (star (WithLp.ofLp v))
  have hc : Continuous P := by
    apply continuous_matrix
    intro i j
    simp only [P, vecMulVec_apply, Pi.star_apply]
    fun_prop
  have ht (v : EuclideanSpace ℂ A) : trace (P v) = (‖v‖ : ℂ)^2 := by
    rw [show trace (P v) = inner ℂ v v by
      rw [EuclideanSpace.inner_eq_star_dotProduct]; exact trace_vecMulVec _ _,
      inner_self_eq_norm_sq_to_K]
    simp
  have he : {ρ : Op A | Pure ρ} = P '' Metric.sphere 0 1 := by
    ext ρ
    constructor
    · rintro ⟨hs,v,rfl⟩
      let x := WithLp.toLp 2 v
      have ht' : (‖x‖ : ℂ)^2 = 1 := (ht x).symm.trans hs.2
      have hn : ‖x‖^2 = (1 : ℝ) := by exact_mod_cast ht'
      refine ⟨x,?_,rfl⟩
      rw [Metric.mem_sphere, dist_zero_right]
      nlinarith [norm_nonneg x]
    · rintro ⟨v,hv,rfl⟩
      rw [Metric.mem_sphere, dist_zero_right] at hv
      exact ⟨⟨posSemidef_vecMulVec_self_star _, by rw [ht, hv]; simp⟩, WithLp.ofLp v, rfl⟩
  rw [he]
  exact (isCompact_sphere _ _).image hc

def pureGraph (A B : Type) [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] :
    Set (Op (A × B) × ℝ) := {p | Pure p.1 ∧ p.2 = H (dropR p.1)}

theorem compact_graph : IsCompact (pureGraph A B) := by
  have hc : Continuous (dropR (A := A) (B := B)) := by
    apply continuous_matrix
    intro i j
    simp only [dropR, of_apply]
    fun_prop
  have hg : ContinuousOn (fun ρ : Op (A × B) => (ρ,H (dropR ρ))) {ρ | Pure ρ} :=
    continuousOn_id.prodMk (H_continuousOn.comp hc.continuousOn
      (fun _ h => (show Pure _ from h).1.left))
  have he : pureGraph A B = (fun ρ : Op (A × B) => (ρ,H (dropR ρ))) '' {ρ | Pure ρ} := by
    ext ⟨ρ,y⟩
    constructor
    · rintro ⟨h,he⟩
      exact ⟨ρ,h,Prod.ext rfl he.symm⟩
    · rintro ⟨σ,h,he⟩
      rw [← he]
      exact ⟨h,rfl⟩
  rw [he]
  exact compact_pure.image_of_continuousOn hg

theorem formation_iff {ρ : Op (A × B)} {y : ℝ} :
    y ∈ formationValues ρ ↔ (ρ,y) ∈ convexHull ℝ (pureGraph A B) := by
  constructor
  · rintro ⟨n,p,φ,hp,hm,rfl⟩
    refine mem_convexHull_of_exists_fintype p.p (fun i => (φ i, H (dropR (φ i))))
      p.nonneg p.norm (fun i => ⟨hp i,rfl⟩) ?_
    ext <;> simp [Prod.fst_sum, Prod.snd_sum, hm]
  · intro h
    obtain ⟨ι,_,w,z,hw,h1,hz,hs⟩ := mem_convexHull_iff_exists_fintype.mp h
    let e := (Fintype.equivFin ι).symm
    let p : Prior (Fintype.card ι) :=
      ⟨w ∘ e,fun i => hw (e i),(Equiv.sum_comp e w).trans h1⟩
    refine ⟨_, p, fun i => (z (e i)).1, fun i => (hz (e i)).1, ?_, ?_⟩
    · have hf := congrArg Prod.fst hs
      rw [Prod.fst_sum] at hf
      exact (Equiv.sum_comp e (fun i => w i • (z i).1)).trans hf
    · have hf := congrArg Prod.snd hs
      rw [Prod.snd_sum] at hf
      change y = ∑ i, w (e i) * H (dropR (z (e i)).1)
      simp_rw [← fun i => (hz i).2]
      exact ((Equiv.sum_comp e (fun i => w i * (z i).2)).trans hf).symm

theorem compact_formation (ρ : Op (A × B)) : IsCompact (formationValues ρ) := by
  let K := convexHull ℝ (pureGraph A B)
  have hk : IsCompact K := compact_hull compact_graph
  have he : formationValues ρ = Prod.snd '' (K ∩ {p | p.1 = ρ}) := by
    ext y
    rw [formation_iff]
    constructor
    · intro h
      exact ⟨(ρ,y),⟨h,rfl⟩,rfl⟩
    · rintro ⟨⟨σ,u⟩,⟨h,hσ⟩,rfl⟩
      change σ = ρ at hσ
      subst σ
      exact h
  rw [he]
  exact (hk.inter_right (isClosed_eq continuous_fst continuous_const)).image continuous_snd


/-- The spectral ensemble witnesses feasibility even when the density has a kernel. -/
theorem State.ensemble {ρ : Op (A × B)} (h : State ρ) :
    (formationValues ρ).Nonempty := by
  obtain ⟨hh,hp,ht⟩ := h.density
  let U : Op (A × B) := hh.eigenvectorUnitary
  let e := (Fintype.equivFin (A × B)).symm
  let p : Prior (Fintype.card (A × B)) :=
    ⟨hh.eigenvalues ∘ e,fun i => Houghton.eig_nonneg_of_psd hh hp (e i),
      (Equiv.sum_comp e hh.eigenvalues).trans (Houghton.sum_eig_of_trace hh ht)⟩
  let v (i : A × B) (a : A × B) := U a i
  let φ (i : A × B) := vecMulVec (v i) (star (v i))
  refine ⟨_,_,p,φ ∘ e,?_,?_,rfl⟩
  · intro i
    refine ⟨⟨posSemidef_vecMulVec_self_star _,?_⟩,v (e i),rfl⟩
    have hu : Uᴴ * U = 1 := Unitary.coe_star_mul_self hh.eigenvectorUnitary
    have he := congrArg (fun M : Op (A × B) => M (e i) (e i)) hu
    simp only [Matrix.mul_apply, conjTranspose_apply, one_apply_eq] at he
    change trace (vecMulVec (v (e i)) (star (v (e i)))) = 1
    rw [trace_vecMulVec, dotProduct_comm]
    exact he
  · refine (Equiv.sum_comp e (fun i => hh.eigenvalues i • φ i)).trans ?_
    refine Eq.trans ?_ (Houghton.herm_decomp hh).symm
    ext a b
    simp only [Matrix.sum_apply, Matrix.smul_apply, φ, v, vecMulVec_apply, Pi.star_apply,
      Matrix.mul_apply, star_eq_conjTranspose, conjTranspose_apply,
      Complex.real_smul]
    apply Finset.sum_congr rfl
    intro i _
    simp [U, diagonal_apply, mul_assoc, mul_comm]

theorem State.EF_minimum {ρ : Op (A × B)} (h : State ρ) :
    IsLeast (formationValues ρ) (EF ρ) :=
  (compact_formation ρ).isLeast_sInf h.ensemble

theorem State.EF_nonneg {ρ : Op (A × B)} (h : State ρ) : 0 ≤ EF ρ := by
  obtain ⟨n,p,φ,hp,_,he⟩ := h.EF_minimum.1
  rw [he]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (p.nonneg i) (hp i).1.left.entropy_nonneg

theorem State.entropy_dim {ρ : Op A} (h : State ρ) : H ρ ≤ Real.log (Fintype.card A) := by
  obtain ⟨hh,hp,ht⟩ := h.density
  have := h.inhabited
  have he := Houghton.ent_group_le Finset.univ hh.eigenvalues (Fintype.card A)
    Fintype.card_pos (le_of_eq Finset.card_univ) (fun i _ => Houghton.eig_nonneg_of_psd hh hp i)
  rw [H_vN, Houghton.vN_eq hh]
  simpa [Houghton.sum_eig_of_trace hh ht, Houghton.ent] using he

theorem State.EF_le_dim {ρ : Op (A × B)} (h : State ρ) : EF ρ ≤ Real.log (Fintype.card A) := by
  obtain ⟨n,p,φ,hp,_,he⟩ := h.EF_minimum.1
  rw [he]
  calc
    _ ≤ ∑ i, p.p i * Real.log (Fintype.card A) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hp i).1.left.entropy_dim (p.nonneg i)
    _ = _ := by rw [← Finset.sum_mul, p.norm, one_mul]


theorem EF_convex {n : ℕ} (p : Prior n) (ρ : Fin n → Op (A × B)) (h : ∀ i, State (ρ i)) :
    EF (∑ i, p.p i • ρ i) ≤ ∑ i, p.p i * EF (ρ i) := by
  have hx := mem_convexHull_of_exists_fintype (s := convexHull ℝ (pureGraph A B))
    p.p (fun i => (ρ i, EF (ρ i))) p.nonneg p.norm
    (fun i => formation_iff.mp (h i).EF_minimum.1) rfl
  rw [(convex_convexHull ℝ _).convexHull_eq] at hx
  have he : (∑ i, p.p i • (ρ i, EF (ρ i))) = (∑ i, p.p i • ρ i, ∑ i, p.p i * EF (ρ i)) := by
    apply Prod.ext <;> simp [Prod.fst_sum, Prod.snd_sum]
  rw [he] at hx
  exact csInf_le (compact_formation _).bddBelow (formation_iff.mpr hx)

end Barrier
