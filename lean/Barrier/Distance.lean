import Barrier.SquareTrace
import Barrier.Schmidt

noncomputable section
open Matrix TwoD
open scoped Classical ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace Barrier
open SquareTrace
set_option linter.unusedSectionVars false
variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

/-- Link the Schatten definition in the challenge to the spectral formula
in the released square-tori proofs. -/
theorem traceNorm_herm {X : Op A} (h : X.IsHermitian) :
    traceNorm X = hermTraceNorm h := by
  have hc (g : ℝ → ℝ) : ContinuousOn g (spectrum ℝ X) :=
    (Matrix.finite_real_spectrum (A := X)).continuousOn g
  have e : cfc Real.sqrt (Xᴴ * X) = cfc (fun t : ℝ => |t|) X := by
    rw [h.eq, ← pow_two, ← cfc_pow_id (R := ℝ) X 2 h.isSelfAdjoint,
      ← cfc_comp' Real.sqrt (fun t : ℝ => t^2) X
        Real.continuous_sqrt.continuousOn (hc _)]
    congr 1
    funext t
    exact Real.sqrt_sq_eq_abs t
  rw [traceNorm, e, Houghton.trace_cfc h, Complex.re_sum]
  rfl

theorem traceNorm_test {X Y : Op A} (h : X.IsHermitian) (hy : ‖Y‖ ≤ 1) :
    |(trace (X*Y)).re| ≤ traceNorm X := by
  rw [traceNorm_herm h]
  exact hermTrace_le h hy

theorem traceNorm_add_le {X Y : Op A} (h : X.IsHermitian) (g : Y.IsHermitian) :
    traceNorm (X+Y) ≤ traceNorm X + traceNorm Y := by
  obtain ⟨U,hU,he⟩ := hermTrace_witness (h.add g)
  rw [traceNorm_herm (h.add g), ← he, mass, Matrix.add_mul, trace_add, Complex.add_re]
  exact add_le_add ((le_abs_self _).trans (traceNorm_test h hU.2))
    ((le_abs_self _).trans (traceNorm_test g hU.2))

theorem variation_triangle {ρ σ τ : Op A} (h : State ρ) (g : State σ) (k : State τ) :
    variation ρ τ ≤ variation ρ σ + variation σ τ := by
  have ht := traceNorm_add_le (h.1.isHermitian.sub g.1.isHermitian)
    (g.1.isHermitian.sub k.1.isHermitian)
  rw [sub_add_sub_cancel] at ht
  unfold variation
  linarith

theorem variation_channel {ρ σ : Op A} (h : State ρ) (g : State σ) (F : Channel A B) :
    variation (F.act ρ) (F.act σ) ≤ variation ρ σ := by
  have hh := h.1.isHermitian.sub g.1.isHermitian
  have he : F.act ρ - F.act σ = pushState F.K (ρ-σ) := by
    simp [Channel.act, pushState, Matrix.mul_sub, Matrix.sub_mul, Finset.sum_sub_distrib]
  rw [variation, variation, he, traceNorm_herm hh, traceNorm_herm (push_herm F.K hh)]
  exact div_le_div_of_nonneg_right
    (hermTrace_contract F.K (by rw [pull_one, F.tp]) hh) (by norm_num)

theorem variation_nonneg {ρ σ : Op A} (h : State ρ) (g : State σ) : 0 ≤ variation ρ σ := by
  rw [variation, traceNorm_herm (h.1.isHermitian.sub g.1.isHermitian)]
  exact div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)

theorem traceNorm_psd {X : Op A} (h : X.PosSemidef) : traceNorm X = (trace X).re := by
  rw [traceNorm_herm h.isHermitian, h.isHermitian.trace_eq_sum_eigenvalues, Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ => abs_of_nonneg (h.eigenvalues_nonneg i)

theorem variation_le_one {ρ σ : Op A} (h : State ρ) (g : State σ) : variation ρ σ ≤ 1 := by
  have ht := traceNorm_add_le h.1.isHermitian g.1.isHermitian.neg
  have he : traceNorm (-σ) = traceNorm σ := by simp [traceNorm]
  rw [he,traceNorm_psd h.1,traceNorm_psd g.1,h.2,g.2, Complex.one_re] at ht
  rw [variation,sub_eq_add_neg]
  linarith

end Barrier
