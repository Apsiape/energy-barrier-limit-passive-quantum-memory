import Barrier.Subdivision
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

theorem patchCost_nn (p : ℝ) (T : Tests d) (K : Alg d) (P : Finset S) (M : Alg d) :
    0 ≤ patchCost p T K P M := Real.sqrt_nonneg _

theorem patchCost_mono (p : ℝ) (T : Tests d) (K : Alg d) (h : P ⊆ Q) (M : Alg d) :
    patchCost p T K P M ≤ patchCost p T K Q M := by
  apply Real.sqrt_le_sqrt
  exact Finset.sum_le_sum_of_subset_of_nonneg h
    (fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

def treeWeight (b : Bounds) (p : ℝ) (l : ℕ) :=
  Real.exp (28 * ((l:ℝ) * b.I₀ * b.J₀) * (1/p))

def treeFan (m : ℕ) (c : ℝ) := 2 + (1+c)^m * m

theorem treeFan_one (m : ℕ) (hc : 0 ≤ c) : 1 ≤ treeFan m c := by
  unfold treeFan
  exact one_le_two.trans (le_add_of_nonneg_right (by positivity))

theorem treeWeight_one (b : Bounds) (hp : 1 < p) (l : ℕ) : 1 ≤ treeWeight b p l := by
  have hj := zero_le_one.trans b.hJ
  have hp' := zero_lt_one.trans hp
  exact Real.one_le_exp (by positivity)

theorem treeWeight_add (b : Bounds) (p : ℝ) (k l : ℕ) :
    treeWeight b p (k+l) = treeWeight b p k * treeWeight b p l := by
  rw [treeWeight,treeWeight,treeWeight,← Real.exp_add,Nat.cast_add]
  ring_nf

theorem treeWeight_mono (b : Bounds) (hp : 1 < p) {k l : ℕ} (hk : k ≤ l) :
    treeWeight b p k ≤ treeWeight b p l := by
  have hj := zero_le_one.trans b.hJ
  have hp' := zero_lt_one.trans hp
  unfold treeWeight
  gcongr

theorem treeWeight_piece (b : Bounds) (hp : 1 < p) (P : Finset S) :
    averageFactor b p P ≤ treeWeight b p P.card ∧
    (1+averageFactor b p P)*Real.exp (24 * siteCost b P * (1/p)) ≤
      2 * treeWeight b p P.card := by
  have hn := siteCost_nn b P
  have hp' := zero_lt_one.trans hp
  constructor
  · rw [averageFactor,treeWeight]
    unfold siteCost at hn ⊢
    gcongr
    norm_num
  have hh : 1+averageFactor b p P ≤ 2*averageFactor b p P := by
    linarith [averageFactor_one b hp P]
  apply (mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le).trans_eq
  rw [averageFactor,mul_assoc,← Real.exp_add,treeWeight,siteCost]
  ring_nf

end Schatten
end Barrier


