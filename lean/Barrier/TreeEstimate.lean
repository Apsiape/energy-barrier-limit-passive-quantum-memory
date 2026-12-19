import Barrier.TreeDef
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

variable {k l m t : ℕ}

def rootTest (n : ℕ) (p : ℝ) (T : Tests d) (K : Alg d) (R : Finset S) (M : Alg d) :=
  (n : ℝ)^3 * Real.sqrt R.card * patchCost p T K R M

theorem rootTest_nn (n : ℕ) (p : ℝ) (T : Tests d) (K : Alg d) (R : Finset S) (M : Alg d) :
    0 ≤ rootTest n p T K R M :=
  mul_nonneg (by positivity) (patchCost_nn _ _ _ _ _)

theorem rootTest_mono (n : ℕ) (p : ℝ) (T : Tests d) (K : Alg d) (h : P ⊆ R) (M : Alg d) :
    rootTest n p T K P M ≤ rootTest n p T K R M := by
  apply mul_le_mul _ (patchCost_mono _ _ _ h _) (patchCost_nn _ _ _ _ _) (by positivity)
  gcongr

theorem leaf_bound (hp : 1 < p) (hh : Bounded b β h) (ht : 1/p ≤ s₀ b)
    (hc : 0 ≤ c) (hn : ∀ x ∈ R, d.dim x ≤ n) (hj : J ⊆ R) (hl : J.card ≤ l)
    (T : Tests d) (M : Alg d) (m t : ℕ) :
    let K := β • energy h
    avoid p K J M ≤ treeFan m c ^ t * treeWeight b p l * rootTest n p T K R M := by
  have hn' := siteCost_nn b J
  have hp' := zero_lt_one.trans hp
  have h₁ : Real.exp (24 * siteCost b J * (1/p)) ≤ treeWeight b p J.card := by
    unfold siteCost at hn' ⊢
    unfold treeWeight
    gcongr
    norm_num
  have h₂ := (h₁.trans (treeWeight_mono b hp hl)).trans
    (le_mul_of_one_le_left (zero_le_one.trans (treeWeight_one b hp l))
      (one_le_pow₀ (treeFan_one m hc) (n := t)))
  apply (patch_exchange hp hh ht J (n := n) (fun x hx => hn x (hj hx)) T M).trans
  rw [mul_comm _ (Real.exp _)]
  exact mul_le_mul h₂ (rootTest_mono _ _ _ _ hj _) (rootTest_nn _ _ _ _ _ _)
    ((Real.exp_pos _).le.trans h₂)

end Schatten
end Barrier


