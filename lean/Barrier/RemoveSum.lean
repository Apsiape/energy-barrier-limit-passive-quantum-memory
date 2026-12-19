import Barrier.RemoveDeriv
import Mathlib.Algebra.Order.Chebyshev

/-! The vector derivative estimate ‖V'(t)‖ ≤ C‖V(t)‖ of Lemma 4.6 of the cited production
estimate, with V(t) = (E_s(α_t(1 ⊗ A_{x,k})))_{x,k} on the joint system and the Euclidean sum
of Schatten norms. The constant depends only on the local bounds and holds for all
0 < s ≤ s₀ uniformly. -/

noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open TwoD TwoD.B
namespace Barrier.Production
set_option linter.unusedSectionVars false

open Schatten

section General
variable {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℝ}

theorem sn_neg' (hp : 1 < p) (X : Op ι) : sn p (-X) = sn p X := by
  rw [show -X = (-1 : ℝ) • X by simp, sn_smul hp, abs_neg, abs_one, one_mul]

/-- The product rule for the error of a commutator. -/
theorem bracket_err (hp : 1 < p) (J σ : Op ι) (w : ℂ) (a b : Op ι) :
    sn p (errW J σ w (bracket a b)) ≤
      (‖a‖ + ‖gam J w a‖) * sn p (errW J σ w b) + (‖b‖ + ‖gam J w b‖) * sn p (errW J σ w a) := by
  rw [bracket, errW_sub, errW_mul, errW_mul, sub_eq_add_neg]
  refine (sn_add hp _ _).trans ?_
  rw [sn_neg' hp]
  have h1 := (sn_add hp (a * errW J σ w b) (errW J σ w a * gam J w b)).trans
    (add_le_add (sn_mul_left hp a _) (sn_mul_right hp _ (gam J w b)))
  have h2 := (sn_add hp (b * errW J σ w a) (errW J σ w b * gam J w a)).trans
    (add_le_add (sn_mul_left hp b _) (sn_mul_right hp _ (gam J w a)))
  calc _ ≤ (‖a‖ * sn p (errW J σ w b) + sn p (errW J σ w a) * ‖gam J w b‖) +
        (‖b‖ * sn p (errW J σ w a) + sn p (errW J σ w b) * ‖gam J w a‖) := add_le_add h1 h2
    _ = _ := by ring

end General

variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
variable {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜]
variable {h : Interaction d} {β : ℝ} {bd : Bounds} {F : Tests d} {σ : Op (𝒜 × Config d)}
  {s p : ℝ}

theorem withSystem_sum {I : Type} (u : Finset I) (X : I → Alg d) :
    withSystem 𝒜 (∑ i ∈ u, X i) = ∑ i ∈ u, withSystem 𝒜 (X i) :=
  map_sum (QIT.oneKron (X := 𝒜) (Y := Config d)) _ _

theorem withSystem_bracket (X Y : Alg d) :
    bracket (withSystem 𝒜 X) (withSystem 𝒜 Y) = withSystem 𝒜 (bracket X Y) := by
  simp only [bracket, withSystem, map_sub, map_mul]

/-- The derivative bound for one letter. -/
theorem letter_deriv (hh : Bounded bd β h) (hs : |s| ≤ s₀ bd) (hp : 1 < p) (t : ℝ) (x : S)
    (k : Labels d x) :
    sn p (errW (jointGen 𝒜 h β) σ (s : ℂ) (Complex.I • bracket (jointGen 𝒜 h β)
      (rotation (jointGen 𝒜 h β) t (withSystem 𝒜 (letter F x k))))) ≤
    3 * bd.J₀ * bd.I₀ * sn p (errW (jointGen 𝒜 h β) σ (s : ℂ)
      (rotation (jointGen 𝒜 h β) t (withSystem 𝒜 (letter F x k)))) +
    3 * (bd.d₀ : ℝ) ^ 2 * (Propagation.multiplier bd * bd.J₀ * 2) *
      ∑ i ∈ touching h {x}, ∑ y ∈ h.supp i, siteErr 𝒜 h β F σ s p t y := by
  set Jg := jointGen 𝒜 h β
  set L := withSystem 𝒜 (letter F x k)
  have hJ : 0 ≤ bd.J₀ := by linarith [bd.hJ]
  have hdx : ‖letter F x k‖ ≤ (bd.d₀ : ℝ) ^ 2 :=
    (letter_bound F x k).trans (pow_le_pow_left₀ (Nat.cast_nonneg _)
      (by exact_mod_cast (hh.1 x).1) 2)
  have hsum : bracket Jg L = ∑ i ∈ touching h {x},
      bracket (withSystem 𝒜 (β • h.term i)) L := by
    rw [show Jg = withSystem 𝒜 (β • energy h) from rfl, withSystem_bracket,
      bracket_sum h β {x} _ (letter_local F x k), withSystem_sum]
    exact Finset.sum_congr rfl fun i _ => (withSystem_bracket _ _).symm
  rw [errW_smul, sn_csmul hp, Complex.norm_I, one_mul, rot_bracket, hsum, map_sum, errW_sum]
  refine (sn_sum hp _ _).trans ?_
  have hterm : ∀ i ∈ touching h {x}, sn p (errW Jg σ (s : ℂ) (rotation Jg t
      (bracket (withSystem 𝒜 (β • h.term i)) L))) ≤
      3 * bd.J₀ * sn p (errW Jg σ (s : ℂ) (rotation Jg t L)) +
      3 * (bd.d₀ : ℝ) ^ 2 * (Propagation.multiplier bd * bd.J₀ * 2 *
        ∑ y ∈ h.supp i, siteErr 𝒜 h β F σ s p t y) := by
    intro i _
    rw [bracket, map_sub, rot_mul, rot_mul, ← bracket]
    refine (bracket_err hp _ _ _ _ _).trans ?_
    have ha : ‖rotation Jg t (withSystem 𝒜 (β • h.term i))‖ ≤ bd.J₀ := by
      rw [rotation_norm (jointGen_herm h β)]
      exact (withSystem_norm _).trans (hh.2 i).2
    have hga : ‖gam Jg (s : ℂ) (rotation Jg t (withSystem 𝒜 (β • h.term i)))‖ ≤ 2 * bd.J₀ :=
      (gam_joint hh hs (hh.2 i).1 (local_scale (term_local h i) β) t).trans
        (by linarith [(hh.2 i).2])
    have hb : ‖rotation Jg t L‖ ≤ (bd.d₀ : ℝ) ^ 2 := by
      rw [rotation_norm (jointGen_herm h β)]
      exact (withSystem_norm _).trans hdx
    have hgb : ‖gam Jg (s : ℂ) (rotation Jg t L)‖ ≤ 2 * (bd.d₀ : ℝ) ^ 2 :=
      (gam_joint hh hs (by simpa using bd.hm) (letter_local F x k) t).trans (by linarith)
    have hea := term_err (𝒜 := 𝒜) (F := F) (σ := σ) hh hs hp t i
    have heb := nonneg p (errW Jg σ (s : ℂ) (rotation Jg t L))
    have hea0 := nonneg p (errW Jg σ (s : ℂ) (rotation Jg t (withSystem 𝒜 (β • h.term i))))
    calc _ ≤ (bd.J₀ + 2 * bd.J₀) * sn p (errW Jg σ (s : ℂ) (rotation Jg t L)) +
          ((bd.d₀ : ℝ) ^ 2 + 2 * (bd.d₀ : ℝ) ^ 2) *
            sn p (errW Jg σ (s : ℂ) (rotation Jg t (withSystem 𝒜 (β • h.term i)))) := by
          gcongr
      _ ≤ _ := by
          have hd0 : 0 ≤ ((bd.d₀ : ℝ) ^ 2 + 2 * (bd.d₀ : ℝ) ^ 2) := by positivity
          nlinarith [mul_le_mul_of_nonneg_left hea hd0]
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum]
  have hc : ((touching h {x}).card : ℝ) ≤ bd.I₀ := by
    have := touching_card hh {x}
    simp only [Finset.card_singleton, one_mul] at this
    exact_mod_cast this
  have h0 := nonneg p (errW Jg σ (s : ℂ) (rotation Jg t L))
  have h0' : 0 ≤ 3 * bd.J₀ * sn p (errW Jg σ (s : ℂ) (rotation Jg t L)) := by positivity
  nlinarith [mul_le_mul_of_nonneg_right hc h0']

/-- Bounded incidence: the square sum of the neighbourhood sums. -/
theorem incid_sq (hh : Bounded bd β h) (u : S → ℝ) (hu : ∀ y, 0 ≤ u y) :
    ∑ x, (∑ i ∈ touching h {x}, ∑ y ∈ h.supp i, u y) ^ 2 ≤
      ((bd.I₀ : ℝ) * bd.m₀) ^ 2 * ∑ y, u y ^ 2 := by
  have hT : ∀ x, touching h {x} = Finset.univ.filter (fun i => x ∈ h.supp i) := fun x => by
    simp [touching]
  have hTc : ∀ x, ((touching h {x}).card : ℝ) ≤ bd.I₀ := fun x => by
    have := touching_card hh {x}
    simp only [Finset.card_singleton, one_mul] at this
    exact_mod_cast this
  have hsc : ∀ i, ((h.supp i).card : ℝ) ≤ bd.m₀ := fun i => by exact_mod_cast (hh.2 i).1
  have h1 : ∀ x, (∑ i ∈ touching h {x}, ∑ y ∈ h.supp i, u y) ^ 2 ≤
      ((bd.I₀ : ℝ) * bd.m₀) * ∑ i ∈ touching h {x}, ∑ y ∈ h.supp i, u y ^ 2 := by
    intro x
    calc _ ≤ ((touching h {x}).card : ℝ) * ∑ i ∈ touching h {x}, (∑ y ∈ h.supp i, u y) ^ 2 :=
          sq_sum_le_card_mul_sum_sq
      _ ≤ (bd.I₀ : ℝ) * ∑ i ∈ touching h {x}, ((bd.m₀ : ℝ) * ∑ y ∈ h.supp i, u y ^ 2) :=
          mul_le_mul (hTc x) (Finset.sum_le_sum fun i _ => sq_sum_le_card_mul_sum_sq.trans
            (mul_le_mul_of_nonneg_right (hsc i) (Finset.sum_nonneg fun _ _ => sq_nonneg _)))
            (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
      _ = _ := by rw [← Finset.mul_sum]; ring
  have h2 : ∀ G : Fin h.count → ℝ, ∑ x, ∑ i ∈ touching h {x}, G i =
      ∑ i, ((h.supp i).card : ℝ) * G i := by
    intro G
    simp only [hT, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Finset.filter_mem_eq_inter,
      Finset.univ_inter]
  have h3 : ∀ φ : S → ℝ, ∑ i, ∑ y ∈ h.supp i, φ y = ∑ y, (incidence h y : ℝ) * φ y := by
    intro φ
    have e : ∀ i, ∑ y ∈ h.supp i, φ y = ∑ y, if y ∈ h.supp i then φ y else 0 := fun i => by
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    simp only [e]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, incidence]
  have hu2 : ∀ y, 0 ≤ u y ^ 2 := fun y => sq_nonneg _
  have hG : ∀ i, 0 ≤ ∑ y ∈ h.supp i, u y ^ 2 := fun i => Finset.sum_nonneg fun y _ => hu2 y
  calc _ ≤ ∑ x, ((bd.I₀ : ℝ) * bd.m₀) * ∑ i ∈ touching h {x}, ∑ y ∈ h.supp i, u y ^ 2 :=
        Finset.sum_le_sum fun x _ => h1 x
    _ = ((bd.I₀ : ℝ) * bd.m₀) * ∑ i, ((h.supp i).card : ℝ) * ∑ y ∈ h.supp i, u y ^ 2 := by
        rw [← Finset.mul_sum, h2]
    _ ≤ ((bd.I₀ : ℝ) * bd.m₀) * ∑ i, (bd.m₀ : ℝ) * ∑ y ∈ h.supp i, u y ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_right (hsc i) (hG i)) (by positivity)
    _ = ((bd.I₀ : ℝ) * bd.m₀) * bd.m₀ * ∑ y, (incidence h y : ℝ) * u y ^ 2 := by
        rw [← Finset.mul_sum, h3]
        ring
    _ ≤ ((bd.I₀ : ℝ) * bd.m₀) * bd.m₀ * ∑ y, (bd.I₀ : ℝ) * u y ^ 2 := by
        gcongr with y
        exact_mod_cast (hh.1 y).2
    _ = _ := by rw [← Finset.mul_sum]; ring

/-- The constant of the vector derivative bound. -/
def derivConst (bd : Bounds) : ℝ :=
  Real.sqrt (2 * (3 * bd.J₀ * bd.I₀) ^ 2 + 2 * (3 * (bd.d₀ : ℝ) ^ 2 *
    (Propagation.multiplier bd * bd.J₀ * 2)) ^ 2 * (bd.d₀ : ℝ) ^ 4 * ((bd.I₀ : ℝ) * bd.m₀) ^ 2)

theorem derivConst_nonneg (bd : Bounds) : 0 ≤ derivConst bd := Real.sqrt_nonneg _

/-- The letter vector on the joint system. -/
def letterVec (𝒜 : Type) [Fintype 𝒜] [DecidableEq 𝒜] (h : Interaction d) (β : ℝ) (F : Tests d)
    (σ : Op (𝒜 × Config d)) (s t : ℝ) : (Σ x : S, Labels d x) → Op (𝒜 × Config d) :=
  fun j => errW (jointGen 𝒜 h β) σ (s : ℂ)
    (rotation (jointGen 𝒜 h β) t (withSystem 𝒜 (letter F j.1 j.2)))

/-- Its derivative. -/
def letterVec' (𝒜 : Type) [Fintype 𝒜] [DecidableEq 𝒜] (h : Interaction d) (β : ℝ) (F : Tests d)
    (σ : Op (𝒜 × Config d)) (s t : ℝ) : (Σ x : S, Labels d x) → Op (𝒜 × Config d) :=
  fun j => errW (jointGen 𝒜 h β) σ (s : ℂ) (Complex.I • bracket (jointGen 𝒜 h β)
    (rotation (jointGen 𝒜 h β) t (withSystem 𝒜 (letter F j.1 j.2))))

theorem letterVec_deriv (s t : ℝ) (j : Σ x : S, Labels d x) :
    HasDerivAt (fun u => letterVec 𝒜 h β F σ s u j) (letterVec' 𝒜 h β F σ s t j) t :=
  errW_rot_deriv _ _ _ _ t

/-- Equation (vprime): ‖V'(t)‖ ≤ C‖V(t)‖. -/
theorem vec_deriv (hh : Bounded bd β h) (hs : |s| ≤ s₀ bd) (hp : 1 < p) (t : ℝ) :
    vnorm p (letterVec' 𝒜 h β F σ s t) ≤ derivConst bd * vnorm p (letterVec 𝒜 h β F σ s t) := by
  set a : (Σ x : S, Labels d x) → ℝ := fun j => sn p (letterVec 𝒜 h β F σ s t j)
  set u : S → ℝ := fun y => siteErr 𝒜 h β F σ s p t y
  set T : S → ℝ := fun x => ∑ i ∈ touching h {x}, ∑ y ∈ h.supp i, u y
  set A := 3 * bd.J₀ * bd.I₀
  set B := 3 * (bd.d₀ : ℝ) ^ 2 * (Propagation.multiplier bd * bd.J₀ * 2)
  have ha0 : ∀ j, 0 ≤ a j := fun j => nonneg _ _
  have hu0 : ∀ y, 0 ≤ u y := fun y => siteErr_nonneg y t
  have hT0 : ∀ x, 0 ≤ T x := fun x => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun y _ => hu0 y
  have hA : 0 ≤ A := by have := bd.hJ; positivity
  have hB : 0 ≤ B := by have := bd.hJ; have := Propagation.multiplier_pos bd; positivity
  have hpt : ∀ j : Σ x : S, Labels d x, sn p (letterVec' 𝒜 h β F σ s t j) ≤ A * a j + B * T j.1 :=
    fun j => letter_deriv hh hs hp t j.1 j.2
  have hsq : ∀ j : Σ x : S, Labels d x, sn p (letterVec' 𝒜 h β F σ s t j) ^ 2 ≤
      2 * (A ^ 2 * a j ^ 2) + 2 * (B ^ 2 * T j.1 ^ 2) := fun j => by
    have h0 := nonneg p (letterVec' 𝒜 h β F σ s t j)
    have h1 := pow_le_pow_left₀ h0 (hpt j) 2
    nlinarith [sq_nonneg (A * a j - B * T j.1)]
  have hlab : ∀ x : S, (Fintype.card (Labels d x) : ℝ) ≤ (bd.d₀ : ℝ) ^ 2 := fun x => by
    simp only [Labels, Fintype.card_fin, Nat.cast_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (hh.1 x).1) 2
  have hu2 : ∀ y, u y ^ 2 ≤ (bd.d₀ : ℝ) ^ 2 * ∑ k : Labels d y, a ⟨y, k⟩ ^ 2 := fun y => by
    calc u y ^ 2 = (∑ k : Labels d y, a ⟨y, k⟩) ^ 2 := rfl
      _ ≤ (Finset.univ : Finset (Labels d y)).card * ∑ k : Labels d y, a ⟨y, k⟩ ^ 2 :=
          sq_sum_le_card_mul_sum_sq
      _ ≤ _ := by
          rw [Finset.card_univ]
          exact mul_le_mul_of_nonneg_right (hlab y) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hVa : vnorm p (letterVec 𝒜 h β F σ s t) ^ 2 = ∑ j, a j ^ 2 := vnorm_sq _ _
  have hsT : ∑ j : Σ x : S, Labels d x, T j.1 ^ 2 ≤
      (bd.d₀ : ℝ) ^ 4 * ((bd.I₀ : ℝ) * bd.m₀) ^ 2 * ∑ j, a j ^ 2 := by
    rw [Fintype.sum_sigma]
    calc ∑ x, ∑ _k : Labels d x, T x ^ 2 = ∑ x, (Fintype.card (Labels d x) : ℝ) * T x ^ 2 := by
          simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ ∑ x, (bd.d₀ : ℝ) ^ 2 * T x ^ 2 :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hlab x) (sq_nonneg _)
      _ = (bd.d₀ : ℝ) ^ 2 * ∑ x, T x ^ 2 := by rw [Finset.mul_sum]
      _ ≤ (bd.d₀ : ℝ) ^ 2 * (((bd.I₀ : ℝ) * bd.m₀) ^ 2 * ∑ y, u y ^ 2) :=
          mul_le_mul_of_nonneg_left (incid_sq hh u hu0) (by positivity)
      _ ≤ (bd.d₀ : ℝ) ^ 2 * (((bd.I₀ : ℝ) * bd.m₀) ^ 2 *
            ∑ y, (bd.d₀ : ℝ) ^ 2 * ∑ k : Labels d y, a ⟨y, k⟩ ^ 2) := by
          gcongr with y
          exact hu2 y
      _ = _ := by
          rw [Fintype.sum_sigma, ← Finset.mul_sum]
          ring
  have hV' : vnorm p (letterVec' 𝒜 h β F σ s t) ^ 2 ≤
      derivConst bd ^ 2 * vnorm p (letterVec 𝒜 h β F σ s t) ^ 2 := by
    rw [vnorm_sq, hVa, derivConst, Real.sq_sqrt (by positivity)]
    calc ∑ j, sn p (letterVec' 𝒜 h β F σ s t j) ^ 2
        ≤ ∑ j, (2 * (A ^ 2 * a j ^ 2) + 2 * (B ^ 2 * T j.1 ^ 2)) := Finset.sum_le_sum fun j _ => hsq j
      _ = 2 * A ^ 2 * ∑ j, a j ^ 2 + 2 * B ^ 2 * ∑ j : Σ x : S, Labels d x, T j.1 ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
          congr 1 <;> exact Finset.sum_congr rfl fun j _ => by ring
      _ ≤ 2 * A ^ 2 * ∑ j, a j ^ 2 + 2 * B ^ 2 *
            ((bd.d₀ : ℝ) ^ 4 * ((bd.I₀ : ℝ) * bd.m₀) ^ 2 * ∑ j, a j ^ 2) := by
          gcongr
      _ = _ := by ring
  have hc := derivConst_nonneg bd
  have hv := vnorm_nonneg p (letterVec 𝒜 h β F σ s t)
  have hv' := vnorm_nonneg p (letterVec' 𝒜 h β F σ s t)
  exact (pow_le_pow_iff_left₀ hv' (mul_nonneg hc hv) two_ne_zero).mp (by rw [mul_pow]; exact hV')

end Barrier.Production
