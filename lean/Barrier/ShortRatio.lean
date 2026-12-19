import Barrier.TailKick

noncomputable section
open Matrix TwoD Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]

open TwoD.B

theorem signed_ratio [Nonempty A] {K D : Op A} {x v : ℝ}
    (h : ∀ y, |y| ≤ |x| → ‖kick K y (K-D)‖ ≤ v) :
    ‖ratioFlow K D x‖ ≤ Real.exp (v*|x|) := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    exact ratioFlow_bound hx fun t ht =>
      h t (by rw [abs_of_nonneg ht.1,abs_of_nonneg hx]; exact ht.2)
  · have he (u : ℝ) (Y : Op A) : boltz u (-Y) = boltz (-u) Y := by
      simp [boltz]
    have ha : ratioFlow K D x = ratioFlow (-K) (-D) (-x) := by
      simp [ratioFlow,he]
    rw [ha,abs_of_nonpos hx]
    apply ratioFlow_bound (neg_nonneg.mpr hx)
    intro t ht
    have hu := h (-t) (by rw [abs_neg,abs_of_nonneg ht.1,abs_of_nonpos hx]; exact ht.2)
    rw [show -K - -D = -(K-D) by abel]
    rw [kick,he,he,Matrix.mul_neg,Matrix.neg_mul,norm_neg]
    exact hu

theorem short_change {d : Sites S} {h : Interaction d} {b : Bounds} {β : ℝ}
    (hh : Bounded b β h) {D : Alg d} (hd : D.IsHermitian)
    {I : Type} [Fintype I] (Y : I → Alg d) (s : I → Finset S)
    (he : β • energy h - D = ∑ i, Y i)
    (hs : ∀ i, (s i).card ≤ b.m₀) (hy : ∀ i, Localizes (s i) (Y i))
    {x : ℝ} (ht : |x| ≤ s₀ b) :
    ‖ratioFlow (β • energy h) D x‖ ≤ Real.exp (2 * (∑ i, ‖Y i‖) * |x|) ∧
    ‖ratioFlow D (β • energy h) x‖ ≤ Real.exp (2 * (∑ i, ‖Y i‖) * |x|) := by
  have := config_ne d
  have hk : (β • energy h).IsHermitian :=
    (show (energy h).IsHermitian by
      change star (∑ i, h.term i) = _
      rw [star_sum]
      exact Finset.sum_congr rfl fun i _ => (h.herm i).eq).smul (by simp [IsSelfAdjoint])
  have hu (t : ℝ) (hu : |t| ≤ s₀ b) :
      ‖kick (β • energy h) t (β • energy h - D)‖ ≤ 2 * ∑ i, ‖Y i‖ := by
    rw [he,kick,Matrix.mul_sum,Matrix.sum_mul,Finset.mul_sum]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => short_kick hh (hs i) (hy i) hu)
  refine ⟨signed_ratio (fun t ht' => hu t (ht'.trans ht)),?_⟩
  have hr : ratioFlow D (β • energy h) x = (ratioFlow (β • energy h) D (-x))ᴴ := by
    rw [ratioFlow,ratioFlow,conjTranspose_mul,(boltz_herm hd _).eq,(boltz_herm hk _).eq,neg_neg]
  rw [hr,Matrix.l2_opNorm_conjTranspose,← abs_neg x]
  exact signed_ratio fun t ht' => hu t (ht'.trans (by rwa [abs_neg]))

end Barrier

