import Barrier.RemoveVector
import Barrier.RelativeState
import Barrier.LocalPrice
import Barrier.TestBasis
import Barrier.LocalNested
import Barrier.RealWave

/-! The derivative estimate (4.vprime) of Lemma 4.6 (removing the Gaussian filters) of the
cited production estimate. For V(t) = (E_s(α_t A_j))_j, the errors at s of the rotated letters
on the joint system, ‖V'(t)‖ ≤ C‖V(t)‖ in the Euclidean sum of Schatten 1/s norms, with C
depending only on the local bounds, for every 0 < s ≤ s₀. Each i[K, A_j] is a sum over the
incident terms; each term is expanded in products of site matrix units, and each unit in
letters; the product rule E_s(AB) = A E_s(B) + E_s(A)Γ_s(B) and the imaginary-time radius
(`short_kick`) bound the factors. Bounded incidence controls the square sum. -/

noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open TwoD TwoD.B
namespace Barrier.Production
set_option linter.unusedSectionVars false

open Schatten

section General
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem rot_mul (K : Op ι) (t : ℝ) (A B : Op ι) :
    rotation K t (A * B) = rotation K t A * rotation K t B := by
  have h : flow K (-(Complex.I * t)) * flow K (Complex.I * t) = 1 := by
    rw [← flow_add, neg_add_cancel, flow_zero]
  simp only [rotation_flow, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (flow K (-(Complex.I * t))) (flow K (Complex.I * t)), h, Matrix.one_mul]

theorem rot_one (K : Op ι) (t : ℝ) : rotation K t 1 = 1 := by
  rw [rotation_flow, Matrix.mul_one, ← flow_add, add_neg_cancel, flow_zero]

theorem rot_self (K : Op ι) (t : ℝ) : rotation K t K = K := by
  have hc : Commute K (flow K (Complex.I * t)) := ((Commute.refl K).smul_right _).exp_right
  rw [rotation_flow, ← hc.eq, Matrix.mul_assoc, ← flow_add, add_neg_cancel, flow_zero,
    Matrix.mul_one]

theorem rot_gam (K : Op ι) (t : ℝ) (w : ℂ) (A : Op ι) :
    gam K w (rotation K t A) = rotation K t (gam K w A) := by
  simp only [gam, rotation_flow, Matrix.mul_assoc, flow_mul_flow, ← flow_add]
  ring_nf

theorem rot_bracket (K : Op ι) (t : ℝ) (A : Op ι) :
    bracket K (rotation K t A) = rotation K t (bracket K A) := by
  rw [bracket, bracket, map_sub, rot_mul, rot_mul, rot_self]

theorem evolve_rot (K A : Op ι) (u : ℝ) : LightCone.evolve K A u = rotation K u A := by
  rw [LightCone.evolve, LightCone.wave_eq, LightCone.wave_eq, rotation_flow,
    mul_comm (u : ℂ) Complex.I]
  congr 2
  push_cast
  ring

theorem errW_sub (K σ : Op ι) (w : ℂ) (A B : Op ι) :
    errW K σ w (A - B) = errW K σ w A - errW K σ w B := by
  simp only [errW, gam, Matrix.mul_sub, Matrix.sub_mul]
  abel

theorem errW_sum {I : Type} (s : Finset I) (K σ : Op ι) (w : ℂ) (A : I → Op ι) :
    errW K σ w (∑ i ∈ s, A i) = ∑ i ∈ s, errW K σ w (A i) := by
  simp only [errW, gam, Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]

theorem errW_one (K σ : Op ι) (w : ℂ) : errW K σ w 1 = 0 := by
  rw [errW, gam, Matrix.mul_one, ← flow_add, add_neg_cancel, flow_zero, Matrix.one_mul,
    Matrix.mul_one, sub_self]

theorem gam_kick (K X : Op ι) (s : ℝ) : gam K (s : ℂ) X = kick K s X := by
  rw [kick, boltz_flow, boltz_flow, gam, Complex.ofReal_neg, neg_neg]

/-- The derivative of the error of a rotated operator. -/
theorem errW_rot_deriv (J σ A : Op ι) (w : ℂ) (t : ℝ) :
    HasDerivAt (fun u => errW J σ w (rotation J u A))
      (errW J σ w (Complex.I • bracket J (rotation J t A))) t := by
  have e : LightCone.evolve J A = fun u => rotation J u A := funext (evolve_rot J A)
  have hf := LightCone.evolve_deriv J A t
  rw [e] at hf
  simp only at hf
  unfold errW gam
  exact (hf.mul_const _).sub (((hf.const_mul _).mul_const _).const_mul _)

/-- Linear combinations inside a rotated error. -/
theorem err_comb {I : Type} (s : Finset I) (c : I → ℂ) (X : I → Op ι) (J σ : Op ι) (w : ℂ)
    (t : ℝ) : errW J σ w (rotation J t (∑ i ∈ s, c i • X i)) =
      ∑ i ∈ s, c i • errW J σ w (rotation J t (X i)) := by
  rw [map_sum, errW_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, errW_smul]

theorem sn_comb {p : ℝ} (hp : 1 < p) {I : Type} (s : Finset I) (c : I → ℂ) (E : I → Op ι) :
    sn p (∑ i ∈ s, c i • E i) ≤ ∑ i ∈ s, ‖c i‖ * sn p (E i) :=
  (sn_sum hp s _).trans (Finset.sum_le_sum fun i _ => (sn_csmul hp (c i) (E i)).le)

end General

section Sites
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

theorem site_supported (x : S) (A : Op (Local d x)) : Supported d {x} (site d x A) := by
  refine ⟨Matrix.of fun i j => A (i ⟨x, Finset.mem_singleton_self x⟩)
    (j ⟨x, Finset.mem_singleton_self x⟩), ?_⟩
  ext i j
  simp [site, embed, Finset.mem_singleton]

theorem letter_local (F : Tests d) (x : S) (k : Labels d x) : Localizes {x} (letter F x k) := by
  obtain ⟨A, hA⟩ := site_supported (d := d) x (F.F x k)
  rw [letter, hA]
  exact embed_local _ _

theorem site_decomp (x : S) (A : Op (Local d x)) :
    site d x A = ∑ a, ∑ b, A a b • unitAt d x a b := by
  ext i j
  by_cases hc : ∀ y, y ≠ x → i y = j y
  · simp only [site, unitAt, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.single_apply, smul_eq_mul]
    simp only [hc, implies_true, ite_true, mul_ite, mul_one, mul_zero]
    rw [Fintype.sum_eq_single (i x) (fun a ha => by simp [ha]),
      Fintype.sum_eq_single (j x) (fun b hb => by simp [hb])]
    simp
  · simp [site, unitAt, hc, Matrix.sum_apply]

theorem letter_bound (F : Tests d) (x : S) (k : Labels d x) :
    ‖letter F x k‖ ≤ (d.dim x : ℝ) ^ 2 := by
  rw [letter, site_decomp]
  calc ‖∑ a, ∑ b, F.F x k a b • unitAt d x a b‖ ≤ ∑ _a : Local d x, ∑ _b : Local d x, (1 : ℝ) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => (norm_sum_le _ _).trans
          (Finset.sum_le_sum fun b _ => ?_))
        rw [norm_smul]
        exact mul_le_one₀ (test_entry F x k a b) (norm_nonneg _) (unit_norm x a b)
    _ = (d.dim x : ℝ) ^ 2 := by simp [Local, pow_two]

end Sites

section Physical
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
variable {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜]

theorem withSystem_norm (X : Alg d) : ‖withSystem 𝒜 X‖ ≤ ‖X‖ :=
  NonUnitalStarAlgHom.norm_apply_le (QIT.oneKron (X := 𝒜) (Y := Config d)) X

theorem withSystem_one : withSystem 𝒜 (1 : Alg d) = 1 := map_one (QIT.oneKron (X := 𝒜) (Y := Config d))

variable {h : Interaction d} {β : ℝ} {bd : Bounds} {F : Tests d} {σ : Op (𝒜 × Config d)}
  {s p : ℝ}

/-- The joint generator. -/
abbrev jointGen (𝒜 : Type) [Fintype 𝒜] [DecidableEq 𝒜] (h : Interaction d) (β : ℝ) :
    Op (𝒜 × Config d) :=
  withSystem 𝒜 (β • energy h)

theorem jointGen_herm (h : Interaction d) (β : ℝ) : (jointGen 𝒜 h β).IsHermitian :=
  herm_system 𝒜 (energy_herm h β)

/-- The summed errors of the rotated letters at one site. -/
def siteErr (𝒜 : Type) [Fintype 𝒜] [DecidableEq 𝒜] (h : Interaction d) (β : ℝ) (F : Tests d)
    (σ : Op (𝒜 × Config d)) (s p t : ℝ) (y : S) : ℝ :=
  ∑ k, sn p (errW (jointGen 𝒜 h β) σ (s : ℂ)
    (rotation (jointGen 𝒜 h β) t (withSystem 𝒜 (letter F y k))))

theorem siteErr_nonneg (y : S) (t : ℝ) : 0 ≤ siteErr 𝒜 h β F σ s p t y :=
  Finset.sum_nonneg fun _ _ => nonneg _ _

/-- Γ_s of a rotated local joint operator costs at most a factor 2. -/
theorem gam_joint (hh : Bounded bd β h) (hs : |s| ≤ s₀ bd) {T : Finset S}
    (hT : T.card ≤ bd.m₀) {X : Alg d} (hX : Localizes T X) (t : ℝ) :
    ‖gam (jointGen 𝒜 h β) (s : ℂ) (rotation (jointGen 𝒜 h β) t (withSystem 𝒜 X))‖ ≤
      2 * ‖X‖ := by
  rw [rot_gam, rotation_norm (jointGen_herm h β), jointGen, ← withSystem_gam, gam_kick]
  exact (withSystem_norm _).trans (short_kick hh hT hX hs)

/-- The error of a site matrix unit is controlled by the errors of the letters there. -/
theorem unit_err (hp : 1 < p) (y : S) (a b : Local d y) (t : ℝ) :
    sn p (errW (jointGen 𝒜 h β) σ (s : ℂ)
      (rotation (jointGen 𝒜 h β) t (withSystem 𝒜 (unitAt d y a b)))) ≤
        siteErr 𝒜 h β F σ s p t y := by
  rw [unit_test F, withSystem, map_sum]
  simp only [map_smul]
  change sn p (errW _ σ _ (rotation _ t (∑ k ∈ Finset.univ, F.F y k b a •
    withSystem 𝒜 (letter F y k)))) ≤ _
  rw [err_comb]
  refine (sn_comb hp _ _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  exact mul_le_of_le_one_left (nonneg _ _) (test_entry F y k b a)

/-- Errors of products of site units, by induction on the support. -/
theorem mask_err (hh : Bounded bd β h) (hs : |s| ≤ s₀ bd) (hp : 1 < p) (t : ℝ)
    (a b : Config d) : ∀ T : Finset S, T.card ≤ bd.m₀ →
      sn p (errW (jointGen 𝒜 h β) σ (s : ℂ)
        (rotation (jointGen 𝒜 h β) t (withSystem 𝒜 (mask T a b)))) ≤
          2 * ∑ y ∈ T, siteErr 𝒜 h β F σ s p t y := by
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro _
    rw [mask_empty, withSystem_one, rot_one, errW_one, sn_zero hp]
    simp
  | @insert y T hy ih =>
    intro hc
    have hcT : T.card ≤ bd.m₀ := (Finset.card_le_card (Finset.subset_insert y T)).trans hc
    have hT := ih hcT
    rw [← Finset.singleton_union, ← mask_union (by simpa using hy : Disjoint {y} T),
      withSystem_mul, rot_mul, errW_mul]
    refine (sn_add hp _ _).trans ?_
    have h1 : sn p (rotation (jointGen 𝒜 h β) t (withSystem 𝒜 (mask {y} a b)) *
        errW (jointGen 𝒜 h β) σ (s : ℂ) (rotation (jointGen 𝒜 h β) t (withSystem 𝒜 (mask T a b))))
        ≤ 2 * ∑ y ∈ T, siteErr 𝒜 h β F σ s p t y := by
      refine (sn_mul_left hp _ _).trans ?_
      rw [rotation_norm (jointGen_herm h β)]
      exact (mul_le_of_le_one_left (nonneg _ _) ((withSystem_norm _).trans
        (mask_bound _ _ _))).trans hT
    have h2 : sn p (errW (jointGen 𝒜 h β) σ (s : ℂ) (rotation (jointGen 𝒜 h β) t
        (withSystem 𝒜 (mask {y} a b))) * gam (jointGen 𝒜 h β) (s : ℂ)
          (rotation (jointGen 𝒜 h β) t (withSystem 𝒜 (mask T a b)))) ≤
        siteErr 𝒜 h β F σ s p t y * 2 := by
      refine (sn_mul_right hp _ _).trans ?_
      have hg := (gam_joint (𝒜 := 𝒜) hh hs hcT (mask_local T a b) t).trans
        (mul_le_of_le_one_right (by norm_num) (mask_bound T a b))
      have hu : sn p (errW (jointGen 𝒜 h β) σ (s : ℂ) (rotation (jointGen 𝒜 h β) t
          (withSystem 𝒜 (mask {y} a b)))) ≤ siteErr 𝒜 h β F σ s p t y := by
        rw [mask_single]
        exact unit_err hp y (a y) (b y) t
      exact mul_le_mul hu hg (norm_nonneg _) (siteErr_nonneg _ _)
    rw [Finset.singleton_union, Finset.sum_insert hy]
    linarith

/-- A rotated error of a bounded combination of operators with bounded errors. -/
theorem comb_err_bound (hp : 1 < p) {I' : Type} [Fintype I'] (c : I' → ℂ)
    (X : I' → Op (𝒜 × Config d)) (J : Op (𝒜 × Config d)) (w : ℂ) (t M E : ℝ)
    (hc : ∀ i, ‖c i‖ ≤ M) (hE : ∀ i, sn p (errW J σ w (rotation J t (X i))) ≤ E) (hM : 0 ≤ M) :
    sn p (errW J σ w (rotation J t (∑ i, c i • X i))) ≤ Fintype.card I' * M * E := by
  rw [err_comb]
  refine (sn_comb hp _ _ _).trans ?_
  have hE0 : ∀ i, 0 ≤ E := fun i => (nonneg _ _).trans (hE i)
  calc ∑ i, ‖c i‖ * sn p (errW J σ w (rotation J t (X i))) ≤ ∑ _i : I', M * E :=
        Finset.sum_le_sum fun i _ => mul_le_mul (hc i) (hE i) (nonneg _ _) hM
    _ = Fintype.card I' * M * E := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

theorem term_embed (hh : Bounded bd β h) (i : Fin h.count) :
    ∃ B : Op (Piece d (h.supp i)), β • h.term i = embed d (h.supp i) B ∧
      ∀ u v, ‖B u v‖ ≤ bd.J₀ := by
  obtain ⟨A, hA⟩ := h.localTerm i
  have hB : β • h.term i = embed d (h.supp i) ((β : ℂ) • A) := by
    rw [hA]
    ext u v
    simp only [embed, Matrix.smul_apply, Matrix.of_apply]
    split_ifs <;> simp [Complex.real_smul]
  refine ⟨(β : ℂ) • A, hB, fun u v => ?_⟩
  rw [← embed_entry (h.supp i) ((β : ℂ) • A) u v, ← hB]
  exact (SquareTrace.entry_le _ _ _).trans (hh.2 i).2

theorem embed_joint (T : Finset S) (B : Op (Piece d T)) :
    withSystem 𝒜 (embed d T B) = ∑ q : Piece d T × Piece d T,
      B q.1 q.2 • withSystem 𝒜 (mask T (extendCfg T q.1) (extendCfg T q.2)) := by
  rw [embed_expand, ← Fintype.sum_prod_type']
  simp only [withSystem, map_sum, map_smul]

/-- The error of one rotated interaction term. -/
theorem term_err (hh : Bounded bd β h) (hs : |s| ≤ s₀ bd) (hp : 1 < p) (t : ℝ)
    (i : Fin h.count) :
    sn p (errW (jointGen 𝒜 h β) σ (s : ℂ)
      (rotation (jointGen 𝒜 h β) t (withSystem 𝒜 (β • h.term i)))) ≤
        Propagation.multiplier bd * bd.J₀ * (2 * ∑ y ∈ h.supp i, siteErr 𝒜 h β F σ s p t y) := by
  obtain ⟨B, hB, he⟩ := term_embed hh i
  have hJ : 0 ≤ bd.J₀ := by linarith [bd.hJ]
  set E := 2 * ∑ y ∈ h.supp i, siteErr 𝒜 h β F σ s p t y with hEdef
  have hS : 0 ≤ E := mul_nonneg (by norm_num) (Finset.sum_nonneg fun y _ => siteErr_nonneg y t)
  have hm : ∀ q : Piece d (h.supp i) × Piece d (h.supp i),
      sn p (errW (jointGen 𝒜 h β) σ (s : ℂ) (rotation (jointGen 𝒜 h β) t
        (withSystem 𝒜 (mask (h.supp i) (extendCfg (h.supp i) q.1)
          (extendCfg (h.supp i) q.2))))) ≤ E := fun q =>
    mask_err (𝒜 := 𝒜) (F := F) (σ := σ) hh hs hp t _ _ (h.supp i) (hh.2 i).1
  have hc := comb_err_bound (σ := σ) hp (fun q : Piece d (h.supp i) × Piece d (h.supp i) =>
    B q.1 q.2) (fun q => withSystem 𝒜 (mask (h.supp i) (extendCfg (h.supp i) q.1)
      (extendCfg (h.supp i) q.2))) (jointGen 𝒜 h β) (s : ℂ) t bd.J₀ E
      (fun q => he q.1 q.2) hm hJ
  have hpc := Propagation.piece_count ((Propagation.active_of_bounded hh).small i)
  have hcard : (Fintype.card (Piece d (h.supp i) × Piece d (h.supp i)) : ℝ) ≤
      Propagation.multiplier bd := by
    rw [Fintype.card_prod, Nat.cast_mul, ← sq]
    exact hpc
  rw [hB, embed_joint]
  refine hc.trans ?_
  gcongr

end Physical

end Barrier.Production
