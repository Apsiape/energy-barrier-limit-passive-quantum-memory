import Barrier.GrowthFlow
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

theorem card_bound (h : State ρ) (hp : ρ.PosDef) (he : ‖QIT.mlog ρ‖ ≤ b) :
    (Fintype.card A:ℝ) ≤ Real.exp b := by
  have ht := trace_order (log_floor hp he)
  rw [trace_smul,trace_one,Complex.real_smul,Complex.re_ofReal_mul,Complex.natCast_re,h.2,
    Complex.one_re,Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _),mul_one] at ht
  exact ht

theorem sqr_state (h : State ρ) (hu : X ∈ unitary (Op A)) : State (sqr ρ X) := by
  refine ⟨(sqr_nonneg h.1 X).posSemidef,?_⟩
  rw [sqr,trace_mul_comm,← Matrix.mul_assoc,show X * Xᴴ = 1 from hu.2,Matrix.one_mul,h.2]

theorem local_log (h : State η) (hp : η.PosDef) (he : ‖QIT.mlog η‖ ≤ b)
    (hu : W ∈ unitary (Alg d)) (P : Finset S) :
    ‖QIT.mlog (localState η W P)‖ ≤ b := by
  have hi := sqr_nonneg (sub_nonneg.mpr (log_floor hp he)).posSemidef W
  rw [sqr,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,
    show Wᴴ*W = 1 from hu.1,sub_nonneg] at hi
  exact (floor_log (avg_state P (sqr_state h hu)) ((norm_nonneg _).trans he)
    (avg_floor P hi)).2

structure RangeOK (s : ℝ) (z : ℂ) : Prop where
  pos : 0 ≤ s
  half : 2*s ≤ 1
  real : |z.re| ≤ 1/2

theorem RangeOK.scaled (h : RangeOK s z) : |2*s*z.re| ≤ 1/2 := by
  rw [abs_mul,abs_of_nonneg (by have := h.pos; positivity : 0 ≤ 2*s)]
  exact (mul_le_of_le_one_left (abs_nonneg _) h.half).trans h.real

theorem RangeOK.shift (h : RangeOK s z) : |((1-2*(s:ℂ))*z).re| ≤ 2 := by
  have he : ((1-2*(s:ℂ))*z).re = z.re-2*s*z.re := by simp [Complex.mul_re]; ring
  rw [he]
  exact (abs_sub _ _).trans (by linarith [h.real,h.scaled])


end Barrier.Multi


