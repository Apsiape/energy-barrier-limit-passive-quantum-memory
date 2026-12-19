import Barrier.MultiSquare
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

open intervalIntegral

theorem interval_nonneg (ht : a ≤ b) (hf : ∀ x, 0 ≤ f x) :
    0 ≤ ∫ x in a..b, f x := by
  rw [integral_of_le ht]
  exact integral_nonneg hf

theorem interval_le (ht : a ≤ b) (hf : Continuous f) (hg : Continuous g)
    (he : ∀ x, f x ≤ g x) :
    (∫ x in a..b, f x) ≤ ∫ x in a..b, g x := by
  rw [integral_of_le ht,integral_of_le ht]
  exact MeasureTheory.integral_mono (hf.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (hg.integrableOn_Icc.mono_set Ioc_subset_Icc_self) he

theorem interval_enlarge (ht : t ∈ Icc a b) (hf : Continuous f) (he : ∀ x, 0 ≤ f x) :
    (∫ x in a..t, f x) ≤ ∫ x in a..b, f x := by
  rw [← integral_add_adjacent_intervals (hf.intervalIntegrable a t)
    (hf.intervalIntegrable t b)]
  exact le_add_of_nonneg_right (interval_nonneg ht.2 he)

theorem interval_trace (hf : Continuous f) (a b : ℝ) :
    (trace (∫ x in a..b, f x)).re = ∫ x in a..b, (trace (f x)).re := by
  symm
  exact (Complex.reCLM.comp ((trCLM A).restrictScalars ℝ)).intervalIntegral_comp_comm
    (hf.intervalIntegrable (μ := volume) a b)

end Barrier.Multi


