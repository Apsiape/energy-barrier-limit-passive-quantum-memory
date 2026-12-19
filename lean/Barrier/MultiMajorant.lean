import Barrier.MultiIntegrated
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

def area (ρ : Op A) (f g : ℝ → Op A) (a b : ℝ) :=
  sqr ρ (f a) + ∫ x in a..b, (sqr ρ (f x) + sqr ρ (g x))

theorem area_ge (h : State ρ) (hd : ∀ t, HasDerivAt f (g t) t) (hg : Continuous g)
    (ht : t ∈ Icc a b) : sqr ρ (f t) ≤ area ρ f g a b := by
  have hf : Continuous f := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have hc := cross_cont ρ hf hg
  have he : (∫ x in a..t, cross ρ (f x) (g x)) = sqr ρ (f t) - sqr ρ (f a) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => sqr_deriv ρ (hd x))
      (hc.intervalIntegrable a t)
  rw [area,add_comm,← sub_le_iff_le_add,← he]
  have ha : Continuous (fun t => sqr ρ (f t) + sqr ρ (g t)) := (sqr_cont ρ hf).add (sqr_cont ρ hg)
  exact (interval_le ht.1 hc ha (fun x => cross_le h.1 _ _)).trans
    (interval_enlarge ht ha (fun _ => add_nonneg (sqr_nonneg h.1 _) (sqr_nonneg h.1 _)))

theorem area_nn (h : State ρ) (ht : a ≤ b) (f g : ℝ → Op A) : 0 ≤ area ρ f g a b :=
  add_nonneg (sqr_nonneg h.1 _) (interval_nonneg ht fun _ =>
    add_nonneg (sqr_nonneg h.1 _) (sqr_nonneg h.1 _))

theorem area_trace (h : State ρ) (hf : Continuous f) (hg : Continuous g) (ht : a ≤ b)
    (hb : ∀ t ∈ Icc a b, ‖f t‖ ≤ u ∧ ‖g t‖ ≤ v) :
    (trace (area ρ f g a b)).re ≤ u^2 + (b-a)*(u^2+v^2) := by
  have ha : Continuous (fun t => sqr ρ (f t) + sqr ρ (g t)) := (sqr_cont ρ hf).add (sqr_cont ρ hg)
  have hc : Continuous (fun t => (trace (sqr ρ (f t) + sqr ρ (g t))).re) :=
    Complex.continuous_re.comp ((trCLM A).continuous.comp ha)
  rw [area,trace_add,Complex.add_re,interval_trace ha]
  apply add_le_add
  · exact (sqr_trace h _).trans (by have := (hb a ⟨le_rfl,ht⟩).1; gcongr)
  have hi : (∫ _ : ℝ in a..b, u^2+v^2) = (b-a)*(u^2+v^2) := by
    rw [intervalIntegral.integral_const,smul_eq_mul]
  rw [← hi]
  apply intervalIntegral.integral_mono_on ht (hc.intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _)
  intro x hx
  rw [trace_add,Complex.add_re]
  obtain ⟨h₁,h₂⟩ := hb x hx
  exact add_le_add ((sqr_trace h _).trans (by gcongr)) ((sqr_trace h _).trans (by gcongr))

end Barrier.Multi


