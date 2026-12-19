import Barrier.BudgetData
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


theorem Base.clock (h : Base μ n w Z) :
    Bound Z (tiny μ w) 4 0 (2*width μ w) := by
  have h₂ := h.num (by norm_num) (by norm_num : (2:ℝ) ≤ 32)
  have hv := h.base (window_pos μ).le ((min_le_left _ _).trans h.one)
  have hw := h.base (Nat.cast_nonneg w) h.wide
  exact (h₂.mul (h₂.mul (hv.mul hw))).relax (by decide) (by norm_num)

theorem Base.premium_size (h : Base μ n w Z) (hs : 0 ≤ s) (hs' : 2*s ≤ 1)
    (hb : 0 ≤ b) (hb' : b ≤ Z) : Bound Z (tiny μ w) 25 0 (premium μ n w s b) := by
  have h₁ := h.num (by norm_num) (by norm_num : (1:ℝ) ≤ 32)
  have h₂ := h.num (by norm_num) (by norm_num : (2:ℝ) ≤ 32)
  have hr := h.base (Circuit.radius_pos _).le h.radius
  have ht := h.base hb hb'
  have hi := termCost_pos (uniformBounds μ)
  have hf := (h.base (Nat.cast_nonneg n) h.card).mul (h.base (by positivity) h.incidence)
  have hv : Bound Z (tiny μ w) 1 0 (2*|s|) := by
    rw [abs_of_nonneg hs]
    exact h.base (by positivity) (hs'.trans h.one)
  have hm := h₁.add (h.clock.mul (h₁.add (hv.mul ht).sq))
  have h₃ := (h₂.mul h₁).mul hr
  have h₄ := (hv.mul ((ht.mul h₃).add (h₂.mul h₁))).sq
  have hg := h₃.sq.add (h.clock.mul (h₃.sq.add h₄))
  exact (hm.add (hf.sq.mul hg)).relax (by decide) (by norm_num)

theorem Base.cover_size (h : Base μ n w Z) (hs : 0 ≤ s) (hs' : 2*s ≤ 1)
    (hb : 0 ≤ b) (hb' : b ≤ Z) :
    Bound Z (tiny μ w) 25 1 (Real.exp (-speed μ*w)*premium μ n w s b) := by
  rw [neg_mul,← tiny_sq]
  exact ((h.error h.pos.le le_rfl).sq.mul (h.premium_size hs hs' hb hb')).relax
    (by decide) (by norm_num)

end Estimates

end Barrier.Multi


