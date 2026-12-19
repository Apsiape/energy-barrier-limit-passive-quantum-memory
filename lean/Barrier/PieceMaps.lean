import Barrier.AveragePatch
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

open TwoD.B Thermal Thermal.Visible
variable {d : Sites S} {P Q R J : Finset S} {b : Bounds} {β s c : ℝ} {h : Interaction d}
variable {K M N : Alg d} {n : ℕ}

variable {ι : Type} {F : ι → Finset S} {D : ι → Finset S}
    {Λ : ι → Alg d →L[ℂ] Alg d}

theorem removal_error (hp : 1 < p) {T : Alg d →L[ℂ] Alg d}
    (h : Removes J R p (1/p) K c T) (M : Alg d) :
    weighted p K (M - T M) ≤ (1+c) * avoid p K R M := by
  obtain ⟨Z,hz,hZ⟩ := avoid_min hp K R M
  have he := (weighted_difference hp K (M-Z) (T (M-Z))).trans
    (add_le_add le_rfl (show weighted p K (T (M-Z)) ≤ c*weighted p K (M-Z) from h.bound _))
  rwa [map_sub,h.fixed Z hz,sub_sub_sub_cancel_right,hZ,← one_add_mul] at he

theorem extend_piece (hp : 1 < p) {T : Alg d →L[ℂ] Alg d}
    (h : Removes J R p (1/p) K c T) (M N : Alg d) :
    weighted p K (M - T N) ≤ (1+c)*avoid p K R M + c*weighted p K (M-N) := by
  apply (weighted_triangle hp _ _ (T M) _).trans
  rw [← map_sub]
  exact add_le_add (removal_error hp h M) (h.bound _)

theorem piece_step {a x y : ℝ} (ha : 1 ≤ a) (hc : 0 ≤ c) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (1+c)*x + c*(a*y) ≤ (1+c)*a*(x+y) := by
  rw [mul_add _ x y,← mul_assoc c]
  exact add_le_add
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) ha) hx)
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) (by linarith)) hy)

/-- Apply one map per child. Only its enlarged support enters the
corresponding distance. No disjointness from the averaging set is needed. -/
theorem piece_product (hp : 1 < p) (hc : 0 ≤ c) (M : Alg d)
    (I : Finset ι) (hs : ∀ i ∈ I, F i ⊆ D i)
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (D i) (D j))
    (hl : ∀ i ∈ I, Removes (F i) (D i) p (1/p) K c (Λ i)) :
    ∃ N, (∀ i ∈ I, Supported d (F i)ᶜ N) ∧
      weighted p K (M-N) ≤ (1+c)^I.card * ∑ i ∈ I, avoid p K (D i) M := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    refine ⟨M,by simp,?_⟩
    simp [weighted,sn_zero hp]
  | @insert i I hi ih =>
    have hI := Finset.subset_insert i I
    obtain ⟨N,hN,he⟩ := ih (fun j hj => hs j (hI hj))
      (fun j hj k hk => hd j (hI hj) k (hI hk)) (fun j hj => hl j (hI hj))
    have hh := hl i (Finset.mem_insert_self _ _)
    refine ⟨Λ i N,?_,?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj'
      · exact hh.range N
      have hne : i ≠ j := fun h => hi (h.symm ▸ hj')
      exact hh.localAction.preserves
        ((hd i (Finset.mem_insert_self _ _) j hj hne).mono_right (hs j hj)) (hN j hj')
    apply (extend_piece hp hh M N).trans
    apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left he hc)).trans
    rw [Finset.card_insert_of_notMem hi,pow_succ',Finset.sum_insert hi]
    exact piece_step (one_le_pow₀ (le_add_of_nonneg_right hc)) hc (avoid_nonneg _ _ _ _)
      (Finset.sum_nonneg fun _ _ => avoid_nonneg _ _ _ _)

end Schatten
end Barrier


