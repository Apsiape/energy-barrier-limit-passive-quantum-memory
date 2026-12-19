import Barrier.PatchRatio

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


theorem shift_weight (hp : 1 < p) (B K T : Op A)
    {r : ℝ} (hr : ‖ratioFlow K T s‖ ≤ r) :
    sn p (B * boltz s T) ≤ sn p (B * boltz s K) * r := by
  rw [← boltz_ratio s K T,← Matrix.mul_assoc]
  exact (sn_mul_right hp _ _).trans (mul_le_mul_of_nonneg_left hr (nonneg _ _))

theorem shift_swap (hp : 1 < p) (U : Twin d) (H K T : Alg d)
    {r : ℝ} (hr : ‖ratioFlow K T s‖ ≤ r) :
    sn p (U * (boltz s T ⊗ₖ H)) ≤ sn p (U * (boltz s K ⊗ₖ H)) * r := by
  have := config_ne d
  have he : boltz s T ⊗ₖ H =
      (boltz s K ⊗ₖ H) * (ratioFlow K T s ⊗ₖ (1 : Alg d)) := by
    rw [← mul_kronecker_mul,boltz_ratio,Matrix.mul_one]
  rw [he,← Matrix.mul_assoc]
  apply (sn_mul_right hp _ _).trans
  apply mul_le_mul_of_nonneg_left _ (nonneg _ _)
  exact (kron_le _ _).trans (by rw [norm_one,mul_one]; exact hr)

theorem extract_outside (hp : 1 < p) (hh : Bounded b β h) (hs : |s| ≤ s₀ b)
    (V : Alg d) (P : Finset S) {e : ℝ}
    (he : swapError p P V (boltz s (β • energy h)) (boltz s (inside h β P)) ≤
      e * sn p (boltz s (inside h β P))) :
    ∃ Z : Alg d, Supported d Pᶜ Z ∧
      sn p ((V-Z)*boltz s (β • energy h)) ≤ e * Real.exp (4 * boundary h β P * |s|) := by
  have := config_ne d
  let H := boltz s (inside h β P)
  let R := boltz s (outside h β P)
  let T := inside h β P + outside h β P
  have hn : 0 < sn p H := boltz_sn_pos hp _ _
  have ht : H * R = boltz s T :=
    (boltz_out (inside_support _ _ _) (outside_support _ _ _) s).symm
  obtain ⟨Z,hz,hb⟩ := swap_extract hp (boltz_support (inside_support h β P) s)
    (boltz_support (outside_support h β P) s) (boltz_support (outside_support h β P) (-s))
    (by simpa using boltz_cancel (-s) (outside h β P)) hn V
  rw [ht] at hb
  obtain ⟨hl,hr⟩ := cut_ratio hh P hs
  refine ⟨Z,hz,(shift_weight hp (V-Z) _ _ hr).trans ?_⟩
  have hd : sn p ((V-Z)*boltz s T) ≤ e * Real.exp (2 * boundary h β P * |s|) := by
    apply le_of_mul_le_mul_right _ hn
    apply hb.trans
    apply (shift_swap hp _ _ _ _ hl).trans
    rw [mul_right_comm e]
    exact mul_le_mul_of_nonneg_right he (Real.exp_pos _).le
  apply (mul_le_mul_of_nonneg_right hd (Real.exp_pos _).le).trans_eq
  rw [mul_assoc,← Real.exp_add]
  ring_nf

/-- Use the reverse of the printed site order. The tails then give the prefix cuts.
The error estimate holds for arbitrary V, and includes the empty patch. -/
theorem exchange (hp : 1 < p) (hh : Bounded b β h) (hs : |s| ≤ s₀ b)
    (F : Tests d) (V : Alg d) (xs : List S) (hx : xs.Nodup)
    {n : ℕ} (hn : ∀ x ∈ xs.toFinset, d.dim x ≤ n) {v : ℝ}
    (hv : ∀ ys zs : List S, xs = ys ++ zs →
      boundary h β xs.toFinset + boundary (internal h xs.toFinset) β zs.toFinset ≤ v) :
    ∃ Z : Alg d, Supported d xs.toFinsetᶜ Z ∧
      sn p ((V-Z)*boltz s (β • energy h)) ≤
        (n : ℝ)^3 * Real.sqrt xs.toFinset.card *
        Real.sqrt (testSquare p F xs.toFinset V (boltz s (β • energy h))) *
        Real.exp (12*v*|s|) := by
  let W := boltz s (β • energy h)
  let H := boltz s (inside h β xs.toFinset)
  have hr (ys zs : List S) (he : xs = ys ++ zs) :
      PrefixBound d zs.toFinset W H (Real.exp (8*v*|s|)) :=
    prefix_bound hh hs (by rw [he,List.toFinset_append]; exact Finset.subset_union_right)
      (hv ys zs he)
  have ht := swap_sweep hp V W H xs hx hr
  have hu := test_cost hp F V W xs.toFinset hn
  replace ht := ht.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hu (nonneg p H)) (Real.exp_pos _).le)
  rw [mul_right_comm _ (sn p H)] at ht
  obtain ⟨Z,hz,hb⟩ := extract_outside hp hh hs V xs.toFinset ht
  refine ⟨Z,hz,hb.trans ?_⟩
  rw [mul_assoc _ (Real.exp _) _,← Real.exp_add]
  have hg : 0 ≤ testSquare p F xs.toFinset V W :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  have hq : boundary h β xs.toFinset ≤ v :=
    (le_add_of_nonneg_right (boundary_nonneg _ _ _)).trans (hv [] xs rfl)
  linarith [mul_le_mul_of_nonneg_right hq (abs_nonneg s)]

end Schatten
end Barrier

