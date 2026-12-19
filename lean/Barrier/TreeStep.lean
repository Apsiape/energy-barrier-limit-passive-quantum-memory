import Barrier.TreeCharges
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

variable {k l m j : ℕ} {x y z : ℝ}

theorem tree_step (b : Bounds) (hp : 1 < p) (hc : 0 ≤ c)
    (hm : j ≤ m) (P : Finset S) (hk : P.card + k ≤ l)
    (hx : 0 ≤ x) (hx' : x ≤ y) (hz : 1 ≤ z) :
    (1+averageFactor b p P)*(x*Real.exp (24*siteCost b P*(1/p))) +
      averageFactor b p P * ((1+c)^j * (j*(z*treeWeight b p k*y))) ≤
        treeFan m c * z * treeWeight b p l * y := by
  have hy := hx.trans hx'
  have hz' := zero_le_one.trans hz
  have h₀ := zero_le_one.trans (treeWeight_one b hp P.card)
  have h₁ := zero_le_one.trans (treeWeight_one b hp k)
  obtain ⟨ha,hb⟩ := treeWeight_piece b hp P
  have h₂ : x ≤ z * treeWeight b p k * y :=
    hx'.trans (le_mul_of_one_le_left hy (one_le_mul_of_one_le_of_one_le hz (treeWeight_one b hp k)))
  have h₃ : (1+c)^j ≤ (1+c)^m := pow_le_pow_right₀ (le_add_of_nonneg_right hc) hm
  rw [mul_comm x,← mul_assoc]
  calc
    _ ≤ 2 * treeWeight b p P.card * (z*treeWeight b p k*y) +
        treeWeight b p P.card * ((1+c)^m * (m*(z*treeWeight b p k*y))) := by
      exact add_le_add (mul_le_mul hb h₂ hx (by positivity))
        (mul_le_mul ha (mul_le_mul h₃
          (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (by positivity))
          (by positivity) (by positivity)) (by positivity) h₀)
    _ = treeFan m c * z * treeWeight b p (P.card+k) * y := by
      rw [treeWeight_add,treeFan]
      ring
    _ ≤ _ := by
      have := zero_le_one.trans (treeFan_one m hc)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (treeWeight_mono b hp hk) (by positivity)) hy

end Schatten
end Barrier


