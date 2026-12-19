import Barrier.EntropyResidual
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

theorem window_cover (hη : State η) (hH : H.IsHermitian)
    (he : Cover (mean η H s law) ξ c)
    (ha : 0 ≤ a) (hv : 0 < v) (hv' : v ≤ 1)
    (hk : tailCost a ≤ v/8) (hc : c ≤ v/8) :
    mean η H s (window a) ≤ (1+v) • ξ := by
  have hm := (near_constant ha hv hv' hk hc (show (0:ℝ) ≤ v/8 by positivity)).1
  have hb : (mass a)⁻¹ * (1+2*c) ≤ 1+v := by
    rw [inv_mul_le_iff₀ hm]
    have ht := mass_lower ha
    nlinarith [mul_le_mul_of_nonneg_right (show 1-v/8 ≤ mass a by linarith)
      (by positivity : 0 ≤ 1+v)]
  rw [mean,window,ProbabilityTheory.cond,integral_smul_measure,ENNReal.toReal_inv]
  apply le_trans _ (smul_le_smul_of_nonneg_right hb he.density.1.nonneg)
  rw [← smul_smul]
  apply smul_le_smul_of_nonneg_left _ (inv_nonneg.mpr hm.le)
  exact (setIntegral_le_integral (phase_integrable η hH s law)
    (Eventually.of_forall fun _ => sqr_nonneg hη.1 _)).trans he.covers

def observe (X : Op A) : Op A →L[ℂ] ℂ :=
  (trCLM A).comp ((ContinuousLinearMap.mul ℂ (Op A)).flip X)

theorem observe_int (hH : H.IsHermitian) (η X : Alg d) (s : ℝ) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] :
    Integrable (fun u => reading (sqr η (phase H s u)) X) ν ∧
    (∫ u, reading (sqr η (phase H s u)) X ∂ν) = reading (mean η H s ν) X := by
  have hi := phase_integrable η hH s ν
  exact ⟨(observe X).integrable_comp hi,(observe X).integral_comp_comm hi⟩


end Barrier.Multi


