import Barrier.FixedPath
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder ComplexConjugate
open TwoD TwoD.B
namespace Barrier.Production
open Schatten
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]
  {K H U : Op S} {β t u v T : ℝ} {P : Propagator S} {L : ℝ → SuperC S}

variable {ρ σ Z : Op A}

/-- The additive log partition constant cancels in the time integral. -/
def free (K ρ : Op A) : ℝ := (trace (ρ * (QIT.mlog ρ + K))).re

theorem free_eq (K : Op A) (h : State ρ) : free K ρ = -Barrier.H ρ + (trace (ρ*K)).re := by
  rw [free,Matrix.mul_add,trace_add,entropy_trace h,Complex.add_re,Complex.neg_re,
    Complex.ofReal_re]

theorem klein (h : State ρ) (hp : ρ.PosDef) (g : State σ) (gp : σ.PosDef) :
    (trace (ρ * QIT.mlog σ)).re ≤ (trace (ρ * QIT.mlog ρ)).re := by
  have he : NormedSpace.exp (QIT.mlog σ) = σ := CFC.exp_log _ gp.isStrictlyPositive
  have hn := Nested.pair_entropy h hp (log_herm σ) (isHermitian_zero (n := A) (α := ℂ))
    (by simp [he,NormedSpace.exp_zero,g.2])
  rw [add_zero,Matrix.mul_add,Matrix.mul_neg,trace_add,trace_neg,Complex.add_re,
    Complex.neg_re] at hn
  linarith

theorem supporting (K : Op A) (h : State ρ) (hp : ρ.PosDef) (g : State σ) (gp : σ.PosDef) :
    (trace ((ρ-σ)*(QIT.mlog σ + K))).re ≤ free K ρ - free K σ := by
  unfold free
  rw [Matrix.sub_mul,trace_sub,Complex.sub_re]
  apply sub_le_sub _ le_rfl
  simp only [Matrix.mul_add,trace_add,Complex.add_re]
  exact add_le_add (klein h hp g gp) le_rfl

theorem supporting' (K : Op A) (h : State ρ) (hp : ρ.PosDef) (g : State σ) (gp : σ.PosDef) :
    free K ρ - free K σ ≤ (trace ((ρ-σ)*(QIT.mlog ρ + K))).re := by
  have ht := supporting K g gp h hp
  rw [← neg_sub ρ σ,Matrix.neg_mul,trace_neg,Complex.neg_re] at ht
  linarith

theorem energy_control (K : Op A) (h : State ρ) (g : State σ) :
    free K ρ - free K σ ≤ Real.log (Fintype.card A) + 2*‖K‖ := by
  rw [free_eq K h,free_eq K g]
  have ha := (Complex.re_le_norm _).trans (h.trace_test K)
  have hb := (neg_le_abs (trace (σ*K)).re).trans ((Complex.abs_re_le_norm _).trans
    (g.trace_test K))
  linarith [h.entropy_nonneg,g.entropy_dim]

end Barrier.Production

