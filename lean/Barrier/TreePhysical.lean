import Barrier.TreeUnroll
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

variable {μ : Micro} {L : ℕ} {periodic : Bool} {loc : S → Point μ L}
variable {l m t : ℕ}

theorem PartitionTree.physical_distance (hp : 1 < p) (hh : Physical μ L periodic loc h Q)
    (hs : 1/p ≤ 1/2) (ht : 1/p ≤ s₀ (uniformBounds μ)) (hc : 0 ≤ c) (hn : R ⊆ Q)
    (T : Tests d) {ρ : Alg d} (hρ : State ρ)
    (tree : PartitionTree R m p (μ.β • energy h) c J t l) :
    let K := μ.β • energy h
    let M := target p K ρ
    avoid p K J M ≤ min 1 (treeFan m c ^ t * treeWeight (uniformBounds μ) p l *
      rootTest μ.dim p T K R M) :=
  tree.distance hp hh.bounds.toBounded hs ht hc (fun x hx => hh.dim x (hn hx)) T hρ

theorem fan_depth (m : ℕ) (hc : 0 ≤ c) {H a : ℝ} (hH : 0 < H) (ht : t ≤ a * Real.log H) :
    treeFan m c ^ t ≤ H ^ (a * Real.log (treeFan m c)) := by
  have hf := treeFan_one m hc
  rw [Real.rpow_def_of_pos hH,← Real.exp_log (pow_pos (zero_lt_one.trans_le hf) t),Real.log_pow,
    Real.exp_le_exp]
  exact (mul_le_mul_of_nonneg_right ht (Real.log_nonneg hf)).trans_eq (by ring)

def treeRate (b : Bounds) (a : ℝ) := 28 * (a * b.I₀ * b.J₀)

theorem tree_charge_log (hp : 1 < p) {H a : ℝ}
    (hl : l ≤ a * (Real.log H)^4) :
    treeWeight b p l ≤ Real.exp (treeRate b a * (1/p) * (Real.log H)^4) := by
  have hj := zero_le_one.trans b.hJ
  have hp' := zero_lt_one.trans hp
  rw [treeWeight,Real.exp_le_exp]
  calc
    _ ≤ 28 * ((a * (Real.log H)^4) * b.I₀ * b.J₀) * (1/p) := by gcongr
    _ = _ := by rw [treeRate]; ring

/-- Quantitative planar estimate with explicit inputs for the subdivision
depth, the sites charged per branch and the tested volume. -/
theorem PartitionTree.planar_bound (hp : 1 < p) (hh : Physical μ L periodic loc h Q)
    (hs : 1/p ≤ 1/2) (ht : 1/p ≤ s₀ (uniformBounds μ)) (hc : 0 ≤ c) (hn : R ⊆ Q)
    (T : Tests d) {ρ : Alg d} (hρ : State ρ)
    (tree : PartitionTree R m p (μ.β • energy h) c J t l)
    {H a v : ℝ} (hH : 0 < H) (hd : t ≤ a * Real.log H)
    (hl : l ≤ a * (Real.log H)^4) (hv : Real.sqrt R.card ≤ v*H) :
    let K := μ.β • energy h
    let M := target p K ρ
    avoid p K J M ≤ min 1 (((μ.dim : ℝ)^3 * v) * H ^ (1+a*Real.log (treeFan m c)) *
      Real.exp (treeRate (uniformBounds μ) a * (1/p) * (Real.log H)^4) *
      patchCost p T K R M) := by
  dsimp only
  apply (tree.physical_distance hp hh hs ht hc hn T hρ).trans
  apply min_le_min le_rfl
  have h₁ := fan_depth m hc hH hd
  have h₂ := tree_charge_log (b := uniformBounds μ) hp hl
  have h₃ := patchCost_nn p T (μ.β • energy h) R (target p (μ.β • energy h) ρ)
  apply (mul_le_mul (mul_le_mul h₁ h₂ (Real.exp_pos _).le (by positivity))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv
      (show 0 ≤ (μ.dim:ℝ)^3 by positivity)) h₃)
    (rootTest_nn _ _ _ _ _ _) (by positivity)).trans_eq
  rw [Real.rpow_add hH,Real.rpow_one]
  ring

end Schatten
end Barrier


