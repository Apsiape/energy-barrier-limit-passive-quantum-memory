import Barrier.MultiCosts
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

open Thermal Thermal.Visible Thermal.Band
variable {μ : Micro} {L : ℕ} {periodic : Bool} {loc : S → Point μ L}
variable {R : Finset S} {ℓ : S → ℕ} {w : ℕ} {h : Interaction d}

/-- Simultaneous domination on the translated interval, including every marginal. -/
theorem uniform (hh : Physical μ L periodic loc h R) (hl : Lipschitz periodic loc R ℓ)
    (e : Ready μ R.card w s) (hη : State η) (hη' : η.PosDef) (hlog : ‖QIT.mlog η‖ ≤ b)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hm : ‖μ.β • energy h‖ ≤ m)
    (hc : Real.exp (-v*w)*premium μ R.card w s m ≤ 1/2) :
    let B := circuit hh hl e.wide
    ∃ T, Cover (mean η B.full s ν) T (Real.exp (-v*w)*premium μ R.card w s m) ∧
      (∀ P, (averageOut P T).PosDef ∧ ‖QIT.mlog (averageOut P T)‖ ≤ b+Real.log 2) ∧
      ∀ x ∈ Icc (-(width μ w)) (width μ w), ∀ P,
        averageOut P (sqr η (phase B.full s x)) ≤ Real.exp (v*w) • averageOut P T ∧
        averageOut P (sqr η (gapPath B s x)) ≤
          Real.exp (-((2*decay μ-v)*w)) • averageOut P T := by
  intro B
  obtain ⟨T,ht,he⟩ := interval_control hh hl e hη ν hm (Real.exp_pos _) (Real.exp_pos _)
    (expense_le _ _ _ _ _ _) hc
  have hk : B.full.IsHermitian := energy_herm _ _
  refine ⟨T,ht,fun P => ht.log_bound hk hη' hlog P,?_⟩
  intro x hx P
  obtain ⟨ha,hb⟩ := he x hx
  rw [neg_mul,Real.exp_neg,inv_inv] at ha
  rw [Real.exp_neg]
  exact ⟨avg_bound _ ha,avg_bound _ hb⟩

end Barrier.Multi


