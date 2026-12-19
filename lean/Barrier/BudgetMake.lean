import Barrier.BudgetSmall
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


structure Geometry (μ : Micro) (w : ℕ) (s : ℝ) : Prop where
  wide : 2*⌊μ.r⌋₊ ≤ w
  space : μ.r < 20*(w:ℝ)
  thick : 0 < w
  low : 0 ≤ s
  high : s < 1/2
  disk : s+2*s*(2*w) ≤ Circuit.radius (uniformBounds μ)
  clock : 1 ≤ windowSize μ*w

theorem Base.budget (h : Base μ n w Z) (hg : Geometry μ w s)
    (he : Z^40*tiny μ w ≤ 1)
    (hb : 0 ≤ b) (hp : 10 ≤ p) (hb' : 30*b ≤ p) (hp' : p ≤ Z) :
    Budget μ n w s b p (speed μ) := by
  have hp₀ : 0 < p := by linarith
  have hl : 2*s ≤ 1 := by linarith [hg.high]
  have hx₀ := (trial_le hp).1
  have hx₁ : trial p ≤ 1 := by
    apply (trial_le hp).2.2.1.le.trans
    rw [div_le_iff₀ (by linarith : 0 < 16*p)]
    linarith
  have hs : ∀ {x : ℝ} {j : ℕ}, Bound Z (tiny μ w) j 1 x → j ≤ 36 → x ≤ trial p :=
    fun h₁ h₂ => (h.small_bound he hp₀ hp' h₁ h₂).trans (by linarith)
  have h₂ := h.num (by norm_num) (by norm_num : (2:ℝ) ≤ 32)
  have hi : 2*bill μ n w ≤ trial p :=
    hs ((h₂.mul h.bill_size).relax (le_refl _) (by norm_num)) (by decide)
  exact ⟨⟨hg.wide,hg.space,hg.low,hl,hg.disk,by linarith⟩,hg.thick,hg.high,hp,hb',
    zero_le_one.trans hg.clock,hs (h.waist hp₀.le hp') (by decide),hi,
    h.small_bound he hp₀ hp' (h.tail_size hg.clock) (by decide),
    h.small_bound he hp₀ hp' (h.cover_size hg.low hl hb (by linarith)) (by decide),
    h.small_bound he hp₀ hp' h.near_size (by decide)⟩

end Estimates

end Barrier.Multi


