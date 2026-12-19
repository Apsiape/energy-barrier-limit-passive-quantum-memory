import Barrier.BudgetRate
noncomputable section
open Matrix TwoD TwoD.B Set MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier.Multi
open SquareTrace Schatten
set_option linter.unusedSectionVars false
variable {A B D : Type} [Fintype A] [Fintype B] [Fintype D]
  [DecidableEq A] [DecidableEq B] [DecidableEq D]
variable {ρ σ τ X Y T U V : Op A} {a b c u v s t p q r : ℝ}
variable {f g : ℝ → Op A}

open Block Propagation
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
variable {H η ξ : Alg d} {B₀ : Block.Circuit d} {m T₀ : ℝ}

open Thermal Thermal.Visible
open scoped ComplexConjugate
variable {I : Type} [Fintype I] {P Q R : Finset S} {z : ℂ}
variable {J K : I → Alg d} {W G L M N : Alg d}

open Example
variable {A₁ A₂ F D₁ : Alg d}

open Thermal.Band Schedule
variable {μ : Micro} {n w : ℕ} {loc : S → Point μ n} {periodic : Bool}
variable {ℓ : S → ℕ} {h : Interaction d}

namespace Estimates
open Shell.Rate
variable {Z T₁ x y : ℝ} {j k : ℕ}


structure Base (μ : Micro) (n w : ℕ) (Z : ℝ) : Prop extends Range Z (tiny μ w) where
  scale : 1024*Real.exp 8 ≤ Z
  cap : Real.exp 2 ≤ Z
  big : 32 ≤ Z
  incidence : 8*μ.z*termCost (uniformBounds μ) ≤ Z
  radius : Circuit.radius (uniformBounds μ) ≤ Z
  order : coefficient (uniformBounds μ) ≤ Z
  card : (n:ℝ) ≤ Z
  wide : (w:ℝ) ≤ Z

theorem Base.num (h : Base μ n w Z) (hx : 0 ≤ x) (he : x ≤ 32) :
    Bound Z (tiny μ w) 1 0 x := h.base hx (he.trans h.big)

theorem Base.price_size (h : Base μ n w Z) :
    Bound Z (tiny μ w) 2 2 (price μ n w) := by
  have hi := termCost_pos (uniformBounds μ)
  have hf := (h.base (Nat.cast_nonneg n) h.card).mul (h.base (by positivity) h.incidence)
  have he := price_le μ n w
  have hd := h.error h.pos.le le_rfl
  have hc := (hf.mul hd.sq).smaller (price_nn μ n w)
    (he.trans (mul_le_mul_of_nonneg_left (tiny_bound (speed_bounds μ).1 w) hf.nn))
  exact hc.relax (by decide) (by norm_num)

theorem Base.order_size (h : Base μ n w Z) :
    Bound Z (tiny μ w) 6 2 (orderPrice μ n w) := by
  have hb := (h.base (coefficient_pos _).le h.order).mul (h.base (Nat.cast_nonneg _) h.card)
  have hw := (h.num (by norm_num) (by norm_num : (4:ℝ) ≤ 32)).mul (h.base (Nat.cast_nonneg _) h.wide)
  have ht := h.error h.pos.le le_rfl
  have he := ht.sq.smaller (Real.exp_pos _).le (tiny_bound (speed_bounds μ).2.1 w)
  exact ((hb.mul hw.sq).mul he).relax (by decide) (by norm_num)

theorem Base.bill_size (h : Base μ n w Z) :
    Bound Z (tiny μ w) 7 2 (bill μ n w) := by
  have h₂ := h.num (by norm_num) (by norm_num : (2:ℝ) ≤ 32)
  have hr := h.base (Circuit.radius_pos _).le h.radius
  exact (((h₂.mul h.price_size).mul hr).add h.order_size).relax (by decide) (by norm_num)

end Estimates

end Barrier.Multi


