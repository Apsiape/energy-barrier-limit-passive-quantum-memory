import Barrier.TreeEstimate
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

variable {l m t : ℕ}

theorem PartitionTree.unroll (hp : 1 < p) (hh : Bounded b β h)
    (hs : 1/p ≤ 1/2) (ht : 1/p ≤ s₀ b) (hc : 0 ≤ c) (hn : ∀ x ∈ R, d.dim x ≤ n)
    (T : Tests d) (M : Alg d) (tree : PartitionTree R m p (β • energy h) c J t l) :
    let K := β • energy h
    avoid p K J M ≤ treeFan m c ^ t * treeWeight b p l * rootTest n p T K R M := by
  induction tree with
  | leaf hj hl => exact leaf_bound hp hh ht hc hn hj hl T M _ _
  | @node J P t k l ι I F D Λ cover hP charge fan sub sep maps children ih =>
    dsimp only at ih ⊢
    have h₁ := subdivision hp hh hs ht P (n := n) (fun x hx => hn x (hP hx))
      T M hc I cover sub sep maps
    apply h₁.trans
    have h₂ := Finset.sum_le_sum ih
    rw [Finset.sum_const,nsmul_eq_mul] at h₂
    have ha := zero_le_one.trans (averageFactor_one b hp P)
    apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h₂ (by positivity)) ha)).trans
    rw [pow_succ' (treeFan m c) t]
    exact tree_step b hp hc fan P charge (rootTest_nn _ _ _ _ _ _)
      (rootTest_mono _ _ _ _ hP _) (one_le_pow₀ (treeFan_one m hc))

theorem PartitionTree.distance (hp : 1 < p) (hh : Bounded b β h)
    (hs : 1/p ≤ 1/2) (ht : 1/p ≤ s₀ b) (hc : 0 ≤ c) (hn : ∀ x ∈ R, d.dim x ≤ n)
    (T : Tests d) {ρ : Alg d} (hρ : State ρ)
    (tree : PartitionTree R m p (β • energy h) c J t l) :
    let K := β • energy h
    let M := target p K ρ
    avoid p K J M ≤ min 1 (treeFan m c ^ t * treeWeight b p l * rootTest n p T K R M) :=
  le_min (avoid_target (zero_lt_one.trans hp) _ _ hρ) (tree.unroll hp hh hs ht hc hn T _)

end Schatten
end Barrier


