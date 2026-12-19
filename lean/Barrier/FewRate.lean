import Barrier.RecoverBound

noncomputable section
open Matrix TwoD Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]

open Filter Topology SquareTrace
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

variable {C D E F : Type} [Fintype C] [Fintype D] [Fintype E] [Fintype F]
  [DecidableEq C] [DecidableEq D] [DecidableEq E] [DecidableEq F]

open Real

theorem omegaD_sqrt {t d : ℝ} (hd : 1 ≤ d) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    omegaD d t ≤ 4 * (1+log d) * √t := by
  rcases ht.eq_or_lt with ht|ht
  · subst t
    simp [omegaD]
  have hs : 0 < √t := by positivity
  have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr hs)
  rw [Real.log_inv,Real.log_sqrt ht.le] at hl
  apply (omegaD_le d ht ht1 (b := 2 * (√t)⁻¹) (by linarith)).trans
  have ht' : t ≤ √t := by
    apply le_of_sq_le_sq _ hs.le
    rw [Real.sq_sqrt ht.le]
    nlinarith
  have h1 : t * (√t)⁻¹ = √t := by
    rw [← div_eq_mul_inv,div_eq_iff hs.ne',Real.mul_self_sqrt ht.le]
  have hn := Real.log_nonneg hd
  nlinarith [mul_le_mul_of_nonneg_right ht' hn,mul_nonneg hn hs.le]

theorem radius_eighth {ρ σ : Op A} {δ : ℝ} (hd : 0 ≤ δ)
    (hv : variation ρ σ ≤ 2 * √δ) :
    √(radius ρ σ) ≤ 2 * δ^(1/8:ℝ) := by
  have he : (δ^(1/8:ℝ))^2 = δ^(1/4:ℝ) := by
    rw [← Real.rpow_mul_natCast hd]
    norm_num
  have hf : (δ^(1/4:ℝ))^2 = √δ := by
    rw [← Real.rpow_mul_natCast hd,Real.sqrt_eq_rpow]
    norm_num
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [mul_pow,he]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [mul_pow,hf]
  nlinarith [sq_nonneg (variation ρ σ),Real.sqrt_nonneg δ]

def fewError (ρ : Op (A × S × B)) :=
  8 * (1 + Real.log (Fintype.card (A × S))) * cmi ρ ^ (1/8:ℝ)

theorem replace_faithful {ρ : Op (A × S × B)} {ζ : Op (C × D)}
    (h : State ρ) (hp : ρ.PosDef) (hz : State ζ) :
    EF (paired (joinLeft ρ) ζ) - EF (paired (dropL ρ) ζ) ≤ fewError ρ := by
  obtain ⟨F,hf⟩ := recover_left h hp
  have hg := h.right.liftLeft F
  have hl := h.joinLeft
  have hd : 1 ≤ smaller (A × S) B := by
    have := hl.left.inhabited
    have := hl.right.inhabited
    unfold smaller
    exact_mod_cast (le_min (Fintype.card_pos (α := A × S)) (Fintype.card_pos (α := B)))
  have hh : smaller (A × S) B ≤ Fintype.card (A × S) := by
    unfold smaller
    exact_mod_cast min_le_left _ _
  apply (sub_le_sub_left (h.right.paired_left_channel hz F) _).trans
  apply (formation_change hl hg hz).trans
  apply (omegaD_sqrt hd (Real.sqrt_nonneg _) (radius_le_one hl hg)).trans
  have h1 := Real.log_nonneg hd
  have h2 := h.cmi_nonneg
  apply (mul_le_mul_of_nonneg_left (radius_eighth h2 hf)
    (show 0 ≤ 4 * (1+log (smaller (A×S) B)) by positivity)).trans
  have hm := Real.log_le_log (show 0 < smaller (A×S) B by linarith) hh
  unfold fewError
  nlinarith [mul_le_mul_of_nonneg_right hm (show 0 ≤ cmi ρ ^ (1/8:ℝ) by positivity)]

end Barrier


