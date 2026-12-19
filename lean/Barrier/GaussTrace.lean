import Barrier.GaussShift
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

def testTrace (X : Op A) : Op A →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun M => (trace (sqr M X)).re
    map_add' := by
      intros
      rw [sqr,Matrix.mul_add,Matrix.add_mul,trace_add,Complex.add_re]
      rfl
    map_smul' := by
      intros
      rw [sqr,Matrix.mul_smul,Matrix.smul_mul,trace_smul,Complex.real_smul,Complex.re_ofReal_mul]
      rfl }

theorem testTrace_nonneg (h : ρ.PosSemidef) (X : Op A) : 0 ≤ testTrace X ρ :=
  (Complex.nonneg_iff.mp (sqr_nonneg h X).posSemidef.trace_nonneg).1

theorem testTrace_mono (he : ρ ≤ σ) (X : Op A) : testTrace X ρ ≤ testTrace X σ := by
  have h := testTrace_nonneg (sub_nonneg.mpr he).posSemidef X
  rwa [map_sub,sub_nonneg] at h

theorem transfer_test (hT : State η) (hh : (averageOut R η).PosDef)
    (hl : Supported d Rᶜ L) (hu : L ∈ unitary (Alg d)) (P : Finset S) (t : ℝ) :
    testTrace (transfer P (averageOut R η) L t) η ≤ 1 := by
  have := config_ne d
  let X := transfer P (averageOut R η) L t
  have hx : Supported d Rᶜ X := transfer_local P (avg_support R η) hl t
  have hy : Supported d Pᶜ X := avg_support P _
  have he := transfer_bound P (avg_state R hT) hh L t
  rw [sqr_average P hy,sqr_average R hx,CStarRing.norm_of_mem_unitary hu,one_pow] at he
  exact he

theorem shift_trace (hη : State η) (hH : H.IsHermitian)
    (he : Cover (mean η H s law) ξ c) (hc : 0 ≤ c) (hw : testTrace W ξ ≤ 1)
    (a t : ℝ) {φ : ℝ → ℂ} (hf : ∀ x ∈ Icc (-a) a,
      ‖φ x‖ ≤ Real.sqrt (testTrace W (sqr η (phase H s (x+t))))) :
    ‖∫ x, φ x ∂window a‖ ≤ (mass a)⁻¹ * (Real.exp (t^2) * (1+c)) := by
  have hi := phase_integrable η hH s law
  apply shifted t (B := fun x => testTrace W (sqr η (phase H s x)))
    (fun x => testTrace_nonneg (sqr_nonneg hη.1 _).posSemidef _) ((testTrace W).integrable_comp hi) _ hf
  rw [ContinuousLinearMap.integral_comp_comm _ hi]
  apply (testTrace_mono he.covers W).trans
  rw [map_smul,smul_eq_mul]
  exact mul_le_of_le_one_right (by positivity) hw


end Barrier.Multi


