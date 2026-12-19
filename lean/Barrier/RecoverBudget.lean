import Barrier.VariationMean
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

variable {β : ℝ}


structure Budget (μ : Micro) (n w : ℕ) (s b p v : ℝ) : Prop where
  ready : Block.Ready μ n w s
  thick : 0 < w
  strict : s < 1/2
  large : 10 ≤ p
  size : 30*b ≤ p
  nonneg : 0 ≤ windowSize μ*w
  tail : 16*p*Real.exp (-(windowSize μ*w))*Real.exp 2 ≤ trial p
  billSmall : 2*bill μ n w ≤ trial p
  omitted : tailCost (windowSize μ*w) ≤ trial p/8
  cover : Real.exp (-v*w)*premium μ n w s b ≤ trial p/8
  boundary : nearError μ n w v ≤ trial p/8

theorem Budget.window_mass (hs : Budget μ n w s b p v) :
    0 < mass (windowSize μ*w) ∧ Real.exp (-v*w)*premium μ n w s b ≤ 1/2 := by
  have he := choose_scale hs.large hs.nonneg hs.tail
  have hx : trial p ≤ 1 := by linarith [he.inside,he.region.half]
  exact ⟨(near_constant hs.nonneg he.point hx hs.omitted hs.cover hs.boundary).1,
    by linarith [hs.cover]⟩

theorem charge_bounded (h : State η) (he : ‖QIT.mlog η‖ ≤ b) (hf : ‖QIT.mlog ξ‖ ≤ b)
    (hp : 10 ≤ p) (hb : 30*b ≤ p) (hs : 0 ≤ s) (ht : 2*s ≤ 1) :
    |(1-2*s)*QIT.relEnt η ξ+1+5| ≤ p := by
  have hd : |QIT.relEnt η ξ| ≤ b+b :=
    (Complex.abs_re_le_norm _).trans ((h.trace_test _).trans
      ((norm_sub_le _ _).trans (add_le_add he hf)))
  have hg : |(1-2*s)*QIT.relEnt η ξ| ≤ b+b := by
    rw [abs_mul,abs_of_nonneg (by linarith : 0 ≤ 1-2*s)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans hd
  rw [abs_le] at hg ⊢
  constructor <;> linarith


end Barrier.Multi


