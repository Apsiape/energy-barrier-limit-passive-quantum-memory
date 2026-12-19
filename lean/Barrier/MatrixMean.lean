import Barrier.AlignedDerivative
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section
open Matrix TwoD Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]


open SquareTrace
namespace Schatten
variable {p q : ℝ} {X Y : Op A}

open NormedSpace
variable {K L W T : Op A}

open TwoD.B
variable {d : Sites S} {P U : Finset S}

open scoped ComplexConjugate
variable {H F J : Op A} {ε : ℝ}

variable {V R D : Op A}

open MeasureTheory
variable {f g a : ℝ → Op A}


def timeMean (f : ℝ → Op A) : Op A := ∫ t in (0:ℝ)..1, f t

theorem mean_sub (hf : Continuous f) (hg : Continuous g) :
    timeMean (fun t => f t - g t) = timeMean f - timeMean g :=
  intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)

theorem mean_left (hf : Continuous f) (T : Op A) :
    timeMean (fun t => T*f t) = T*timeMean f :=
  (leftM T).intervalIntegral_comp_comm (hf.intervalIntegrable _ _)

theorem mean_right (hf : Continuous f) (T : Op A) :
    timeMean (fun t => f t*T) = timeMean f*T :=
  (rightM T).intervalIntegral_comp_comm (hf.intervalIntegrable _ _)

theorem mean_norm (h : ∀ t ∈ Icc (0:ℝ) 1, ‖f t‖ ≤ ε) : ‖timeMean f‖ ≤ ε := by
  have ht : ∀ t ∈ uIoc (0:ℝ) 1, ‖f t‖ ≤ ε := by
    rw [uIoc_of_le zero_le_one]
    exact fun t ht => h t ⟨ht.1.le,ht.2⟩
  simpa [timeMean] using intervalIntegral.norm_integral_le_of_norm_le_const ht

theorem mean_close (hf : Continuous f) (h : ∀ t ∈ Icc (0:ℝ) 1, ‖f t-1‖ ≤ ε) :
    ‖timeMean f-1‖ ≤ ε := by
  have ht := mean_norm (f := fun t => f t-1) h
  rw [mean_sub hf (continuous_const (y := 1))] at ht
  simpa [timeMean,intervalIntegral.integral_const] using ht

theorem mean_support {f : ℝ → Alg d} (hf : Continuous f) (h : ∀ t, Supported d Pᶜ (f t)) :
    Supported d Pᶜ (timeMean f) := by
  have he : averageOut P (timeMean f) = timeMean f := by
    have ha := (averageMap d P).intervalIntegral_comp_comm
      (hf.intervalIntegrable (μ := volume) 0 1)
    simpa only [timeMean,avg_apply,avg_fixed (h _)] using ha.symm
  exact he ▸ avg_support P (timeMean f)

theorem mean_herm (hf : Continuous f) (h : ∀ t, (f t).IsHermitian) :
    (timeMean f).IsHermitian := by
  let C : Op A →L[ℝ] Op A := LinearMap.toContinuousLinearMap
    { toFun := Matrix.conjTranspose
      map_add' := fun X Y => conjTranspose_add _ _
      map_smul' := fun r X => by simp }
  have he : ∀ t, C (f t) = f t := fun t => (h t).eq
  have ha := C.intervalIntegral_comp_comm (hf.intervalIntegrable (μ := volume) 0 1)
  simp only [he] at ha
  exact ha.symm

end Schatten
end Barrier

