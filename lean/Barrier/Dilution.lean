import Barrier.MeanWeight

noncomputable section
open Matrix TwoD Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]

open Filter Topology SquareTrace
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

variable {m n : ℕ} {τ : Op (Registers A B m)} {η : Op (A × B)}

variable {r : ℕ}

theorem layout_cross_bound (hm : 1 ≤ m) (he : State η) (hp : ∀ i, matchedPair τ i = η)
    {M : Op (Registers A B m)} (hM : M * copies η m = τ - copies η m)
    {e f : Layout m n} {u v : Fin m → Fin r}
    (hg : ∀ j k, e (.inl j) = f (.inl k) → j = k ∧ u j = v k) :
    (trace (place e M 1 * copies η (m+n) * (place f M 1)ᴴ)).re ≤
      clashes u v * weightSq (copies η m) M := by
  have hn := weightSq_nonneg (he.copied m) M
  by_cases ha : Apart e f
  · rw [place_orthogonal he hp hM ha,Complex.zero_re]
    exact mul_nonneg (clashes_nonneg _ _) hn
  apply (trace_weight_le (he.copied _) _ _ (by rw [place_weight e M he,place_weight f M he])).trans
  rw [place_weight e M he]
  exact le_mul_of_one_le_left hn (clashes_ge hm hg ha)

theorem dilute_grid (hm : 1 ≤ m) (ht : State τ) (he : State η) (hp : ∀ i, matchedPair τ i = η)
    {M : Op (Registers A B m)} (hM : M * copies η m = τ - copies η m)
    (hr : 0 < r) (hsize : m*r ≤ m+n) :
    ∃ Y : Op (Registers A B (m+n)), LocalMix (paired τ (copies η n)) Y ∧
      purified (copies η (m+n)) Y ^ 2 ≤ (m:ℝ)^2 * weightSq (copies η m) M / r^2 := by
  let _ : NeZero r := ⟨hr.ne'⟩
  obtain ⟨e,hg⟩ := grid_layouts hsize
  let p := (Fintype.card (Fin m → Fin r) : ℝ)⁻¹
  have hs : ∑ _i : Fin m → Fin r, p = 1 := by
    have hk : (Fintype.card (Fin m → Fin r) : ℝ) ≠ 0 := by positivity
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_inv_cancel₀ hk]
  have hl := place_average τ η e (fun _ => p) (fun _ => by unfold p; positivity) hs
  have hy := hl.state (ht.paired_state (he.copied _))
  refine ⟨_,hl,?_⟩
  rw [purified_symm]
  have hd := average_difference (W := copies η (m+n)) (X := fun u => place (e u) M 1)
    (Y := fun u => place (e u) τ (copies η n)) hs (fun u => place_difference _ hM)
  exact (purified_weight hy (he.copied _) hd).trans
    (clash_bound hr _ _ (weightSq_nonneg (he.copied _) M)
      (fun u v => layout_cross_bound hm he hp hM (hg u v)))

theorem dilution_rate (hm : 1 ≤ m) (hn : m ≤ n) (hr : 0 < r) (hs : n ≤ m*r)
    {x c : ℝ} (hc : 0 ≤ c) (hx : x^2 ≤ (m:ℝ)^2 * c / r^2) :
    x ≤ ((m:ℝ)^2 * Real.sqrt c) / n := by
  have h1 : x ≤ m * Real.sqrt c / r := by
    have he : ((m:ℝ) * Real.sqrt c / r)^2 = (m:ℝ)^2 * c / r^2 := by
      rw [div_pow,mul_pow,Real.sq_sqrt hc]
    exact le_of_sq_le_sq (hx.trans_eq he.symm) (by positivity)
  have h2 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h3 : (n:ℝ) ≤ m*r := by exact_mod_cast hs
  apply h1.trans
  rw [div_le_div_iff₀ (by positivity) h2]
  exact (mul_le_mul_of_nonneg_left h3 (show 0 ≤ (m:ℝ) * Real.sqrt c by positivity)).trans_eq
    (by ring)

theorem single_geometry : SingleGeometry := by
  intro A B _ _ _ _ m hm τ η ht he hp
  obtain ⟨M,hM⟩ := pair_difference ht he hp
  refine ⟨(m:ℝ)^2 * Real.sqrt (weightSq (copies η m) M),by positivity,?_⟩
  intro n hn
  let r := n / m + 1
  have hr : 0 < r := Nat.succ_pos _
  have hsize : m*r ≤ m+n := by
    unfold r
    rw [Nat.mul_succ,Nat.add_comm]
    exact Nat.add_le_add_left (Nat.mul_div_le n m) _
  have hs : n ≤ m*r := by
    have hh := Nat.mod_lt n hm
    have he' := Nat.mod_add_div n m
    unfold r
    rw [Nat.mul_succ]
    omega
  obtain ⟨Y,hy,hb⟩ := dilute_grid hm ht he hp hM hr hsize
  exact ⟨Y,hy,dilution_rate hm hn hr hs (weightSq_nonneg (he.copied _) _) hb⟩

/-- Regularized broadcasting for all finite states with equal pair marginals. -/
theorem broadcast_bound : BroadcastBound :=
  broadcast_of_geometry (geometry_of_single single_geometry)

theorem TheoremD : TheoremD_statement := theoremD_of_broadcast broadcast_bound

end Barrier


