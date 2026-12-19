import Barrier.PatchWeights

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
variable {b : Bounds} {β : ℝ} {h : Interaction d} {s : ℝ}

theorem boltz_cancel (s : ℝ) (K : Op A) : boltz s K * boltz (-s) K = 1 := by
  rw [← boltz_add,add_neg_cancel]
  simp [boltz]

theorem boltz_ratio (s : ℝ) (K T : Op A) :
    boltz s K * ratioFlow K T s = boltz s T := by
  rw [ratioFlow,← Matrix.mul_assoc,boltz_cancel,Matrix.one_mul]

theorem boltz_support {K : Alg d} (h : Supported d P K) (s : ℝ) :
    Supported d P (boltz s K) :=
  support_iff_miss.mpr fun x hx a b =>
    ((support_iff_miss.mp h x hx a b).smul_left (-s)).exp_left

theorem boltz_out {K T : Alg d} (h : Supported d P K) (g : Supported d Pᶜ T) (s : ℝ) :
    boltz s (K+T) = boltz s K * boltz s T := by
  unfold boltz
  rw [smul_add]
  exact Matrix.exp_add_of_commute _ _ (((commute_outside h g).smul_left _).smul_right _)

theorem boltz_sn_pos [Nonempty A] (hp : 1 < p) (s : ℝ) (K : Op A) :
    0 < sn p (boltz s K) := by
  refine lt_of_le_of_ne (nonneg _ _) ?_
  intro he
  have hc := boltz_cancel s K
  rw [zero_of_sn_zero (zero_lt_one.trans hp) he.symm,Matrix.zero_mul] at hc
  exact zero_ne_one hc

theorem prefix_of_ratio (Q : Finset S) (K L K' L' : Alg d)
    (hc : Commute (siteSwap d Q) (boltz s K' ⊗ₖ boltz s L'))
    {r t : ℝ} (hk : ‖ratioFlow K K' s‖ ≤ r ∧ ‖ratioFlow K' K s‖ ≤ r)
    (hl : ‖ratioFlow L L' s‖ ≤ t ∧ ‖ratioFlow L' L s‖ ≤ t) :
    PrefixBound d Q (boltz s K) (boltz s L) (r*t*(r*t)) := by
  let U := siteSwap d Q
  let R := ratioFlow K K' s ⊗ₖ ratioFlow L L' s
  let T := ratioFlow K' K s ⊗ₖ ratioFlow L' L s
  refine ⟨R * U * T,?_,?_⟩
  · rw [← Matrix.mul_assoc,← Matrix.mul_assoc]
    unfold R T U
    rw [← mul_kronecker_mul,boltz_ratio,boltz_ratio,← hc.eq,Matrix.mul_assoc,
      ← mul_kronecker_mul,boltz_ratio,boltz_ratio]
  · have hr : ‖R‖ ≤ r*t := (kron_le _ _).trans
      (mul_le_mul hk.1 hl.1 (norm_nonneg _) ((norm_nonneg _).trans hk.1))
    have ht : ‖T‖ ≤ r*t := (kron_le _ _).trans
      (mul_le_mul hk.2 hl.2 (norm_nonneg _) ((norm_nonneg _).trans hk.2))
    have hu : ‖R*U‖ ≤ r*t := (norm_mul_le _ _).trans (by
      rw [show ‖U‖ = 1 from swap_norm _ _,mul_one]; exact hr)
    exact (norm_mul_le _ _).trans (mul_le_mul hu ht (norm_nonneg _) ((norm_nonneg _).trans hr))

theorem prefix_bound (hh : Bounded b β h) (hs : |s| ≤ s₀ b) {Q : Finset S} (hq : Q ⊆ P)
    {v : ℝ} (hv : boundary h β P + boundary (internal h P) β Q ≤ v) :
    PrefixBound d Q (boltz s (β • energy h)) (boltz s (inside h β P)) (Real.exp (8*v*|s|)) := by
  have hu := cut_ratio hh Q hs
  have hw := cut_ratio (internal_bound hh P) Q hs
  rw [inside_restrict hq] at hw
  have hc : Commute (siteSwap d Q)
      (boltz s (inside h β Q + outside h β Q) ⊗ₖ
       boltz s (inside h β Q + outside (internal h P) β Q)) := by
    rw [boltz_out (inside_support _ _ _) (outside_support _ _ _) s,
      boltz_out (inside_support _ _ _) (outside_support _ _ _) s]
    exact swap_split (boltz_support (inside_support _ _ _) _)
      (boltz_support (outside_support _ _ _) _) (boltz_support (outside_support _ _ _) _)
  obtain ⟨L,he,hl⟩ := prefix_of_ratio Q _ _ _ _ hc hu hw
  refine ⟨L,he,hl.trans ?_⟩
  rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  have ht : boundary h β Q + boundary (internal h P) β Q ≤ 2 * v := by
    linarith [boundary_prefix (β := β) (h := h) hq, boundary_nonneg h β P]
  linarith [mul_le_mul_of_nonneg_right ht (abs_nonneg s)]

end Schatten
end Barrier

