import Barrier.SiteDistance

noncomputable section
open Matrix TwoD Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]

open TwoD.B Schatten
namespace Propagation
variable {d : Sites S} {F X Y : Finset S}
variable {H K J V W U R P T : Alg d}
variable {u v t p c M : ℝ}

open Filter Topology
variable {b C N τ : ℝ} {w : S → ℝ}

variable {a : Bounds} {β : ℝ} {h : Interaction d}

variable {μ : Micro} {L : ℕ} {periodic : Bool} {loc : S → Point μ L}

open SquareTrace
variable {φ : Alg d →L[ℂ] ℂ}


def block (x : S) (i j : Local d x) (U : Alg d) :=
  ∑ k, unitAt d x k i * U * unitAt d x j k

theorem block_norm (x : S) (i j : Local d x) (U : Alg d) : ‖block x i j U‖ ≤ ‖U‖ := by
  let V (k : Local d x) := unitAt d x i k
  have hv : pull V 1 = 1 := by
    simp only [V,pull_one,unit_adj,unit_mul,ite_true,unit_sum]
  have he : block x i j U = pull V (U * unitAt d x j i) := by
    simp only [block,pull,V,unit_adj,Matrix.mul_assoc,unit_mul,ite_true]
  rw [he]
  exact (pull_norm _ hv.le _).trans ((norm_mul_le _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) (unit_norm _ _ _)))

theorem block_right (x : S) (i j a b : Local d x) (U : Alg d) :
    block x i j U * unitAt d x a b = unitAt d x a i * U * unitAt d x j b := by
  have he (k : Local d x) : unitAt d x k i * U * unitAt d x j k * unitAt d x a b =
      if k = a then unitAt d x k i * U * unitAt d x j b else 0 := by
    rw [Matrix.mul_assoc,unit_mul,mul_ite,Matrix.mul_zero]
  simp [block,Matrix.sum_mul,he]

theorem block_miss (x : S) (i j : Local d x) (U : Alg d) : Miss x (block x i j U) := by
  intro a b
  have he (k : Local d x) : unitAt d x a b * (unitAt d x k i * U * unitAt d x j k) =
      if k = b then unitAt d x a i * U * unitAt d x j k else 0 := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,unit_mul]
    by_cases h : k = b <;> simp [h,Ne.symm]
  rw [Commute,SemiconjBy,block_right]
  simp [block,Matrix.mul_sum,he]

theorem block_support {x : S} (hx : x ∉ Y) (hu : Supported d Yᶜ U)
    (i j : Local d x) : Supported d (insert x Y)ᶜ (block x i j U) := by
  have hi (k l : Local d x) : Supported d Yᶜ (unitAt d x k l) :=
    support_mono (local_unit_support _ _ _) (by simpa using hx)
  apply support_iff_miss.mpr
  intro y hy
  have hy' : y ∈ insert x Y := by simpa only [Finset.mem_compl,not_not] using hy
  rcases Finset.mem_insert.mp hy' with rfl | ha
  · exact block_miss _ _ _ _
  intro a b
  show _ * _ = _ * _
  rw [block,Matrix.sum_mul,Matrix.mul_sum]
  exact Finset.sum_congr rfl fun k _ => (support_iff_miss.mp
    (support_prod (support_prod (hi k i) hu) (hi j k)) y (by simpa using ha) a b).eq

theorem block_sum (x : S) (U : Alg d) :
    (∑ i, ∑ j, block x i j U * unitAt d x i j) = U := by
  simp only [block_right,← Matrix.mul_sum,← Matrix.sum_mul,unit_sum,Matrix.one_mul,Matrix.mul_one]

end Propagation
end Barrier

