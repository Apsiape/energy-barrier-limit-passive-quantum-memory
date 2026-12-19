import Barrier.ShellPrior
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
open TwoD TwoD.B
namespace Barrier.Shell
open Schatten Propagation SquareTrace
set_option linter.unusedSectionVars false
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S} {h : Interaction d}
variable {μ : Micro} {L : ℕ} {periodic : Bool} {loc : S → Point μ L}
variable {R P X Y Q F : Finset S} {w u v : ℝ} {i j m : ℕ} {ρ σ : Alg d}

namespace Rate
variable {z t α β x y : ℝ} {n l k : ℕ}

/-- A polynomial coefficient times a power of a common error in (0,1]. -/
structure Range (z t : ℝ) : Prop where
  large : 2 ≤ z
  pos : 0 < t
  small : t ≤ 1

structure Bound (z t : ℝ) (n : ℕ) (α x : ℝ)  : Prop extends Range z t where
  nn : 0 ≤ x
  le : x ≤ z^n*t^α

theorem Range.one (h : Range z t) : 1 ≤ z := by linarith [h.large]
theorem Range.zero (h : Range z t) : 0 ≤ z := zero_le_one.trans h.one

theorem Range.base (h : Range z t) (hx : 0 ≤ x) (hu : x ≤ z) : Bound z t 1 0 x :=
  ⟨h,hx,by simpa using hu⟩

theorem Range.error (h : Range z t) (hx : 0 ≤ x) (hu : x ≤ t) : Bound z t 0 1 x :=
  ⟨h,hx,by simpa using hu⟩

theorem Bound.relax (h : Bound z t n α x) (hn : n ≤ l) (ha : β ≤ α) :
    Bound z t l β x := by
  have h₀ := h.zero
  exact ⟨h.toRange,h.nn,h.le.trans (mul_le_mul (pow_le_pow_right₀ h.one hn)
    (Real.rpow_le_rpow_of_exponent_ge h.pos h.small ha)
    (Real.rpow_nonneg h.pos.le _) (by positivity))⟩

theorem Bound.smaller (h : Bound z t n α x) (hy : 0 ≤ y) (he : y ≤ x) :
    Bound z t n α y := ⟨h.toRange,hy,he.trans h.le⟩

theorem Bound.mul (h : Bound z t n α x) (g : Bound z t l β y) :
    Bound z t (n+l) (α+β) (x*y) := by
  refine ⟨h.toRange,mul_nonneg h.nn g.nn,?_⟩
  apply (mul_le_mul h.le g.le g.nn (h.nn.trans h.le)).trans_eq
  rw [pow_add,Real.rpow_add h.pos]
  ring

theorem Bound.add (h : Bound z t n α x) (g : Bound z t l β y) :
    Bound z t (max n l+1) (min α β) (x+y) := by
  have h₁ := h.relax (le_max_left n l) (min_le_left α β)
  have h₂ := g.relax (le_max_right n l) (min_le_right α β)
  refine ⟨h.toRange,add_nonneg h.nn g.nn,?_⟩
  apply (add_le_add h₁.le h₂.le).trans
  rw [← two_mul,pow_succ,mul_comm (z^(max n l)) z,mul_assoc]
  exact mul_le_mul_of_nonneg_right h.large (h.nn.trans h₁.le)

theorem Bound.sq (h : Bound z t n α x) : Bound z t (n+n) (α+α) (x^2) := by
  rw [pow_two]
  exact h.mul h

theorem Bound.root (h : Bound z t n α x) (hb : 0 ≤ β) (hb' : β ≤ 1) :
    Bound z t n (α*β) (x^β) := by
  have h₁ := one_le_pow₀ h.one (n := n)
  refine ⟨h.toRange,Real.rpow_nonneg h.nn _,(Real.rpow_le_rpow h.nn h.le hb).trans ?_⟩
  rw [Real.mul_rpow (zero_le_one.trans h₁) (Real.rpow_nonneg h.pos.le _),← Real.rpow_mul h.pos.le]
  exact mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le h₁ hb').trans_eq (Real.rpow_one _))
    (Real.rpow_nonneg h.pos.le _)

end Rate

end Barrier.Shell


