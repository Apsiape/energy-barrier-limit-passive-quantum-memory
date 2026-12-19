import Barrier.VariationTrace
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

theorem pulse_zero (H : Alg d) (s u : ℝ) : pulse H s u 0 = phase H s u := by
  simp [pulse,Block.phase,mul_assoc]

theorem middle_zero (h : η.PosDef) (P : Finset S) (H : Alg d) (s u : ℝ) :
    middle P η H s u 0 = localState η (phase H s u) P := by
  rw [middle,pulse_zero,mul_zero,add_zero,mpow_one h]
  rfl

theorem right_zero (H G : Alg d) (s u : ℝ) : commonRight H G s u 0 = 1 := by
  rw [commonRight,add_zero,mul_zero,flow_zero,Matrix.mul_one,Block.phase,← flow_add]
  push_cast
  rw [show 2*(s:ℂ)*(u*Complex.I)+ -2*(s:ℂ)*u*Complex.I=0 by ring,flow_zero]

theorem match_zero (h : H.PosDef) (P : Finset S) {L : ℂ → Alg d} (hl : L 0 = 1) :
    matchLeft P H L 0 = 1 := by
  rw [matchLeft,hl,Matrix.mul_one,sub_zero,mpow_one h,zero_sub]
  simpa only [mpow_one (avg_positive P h)] using mpow_inv (averageOut P H) 1

theorem left_zero (h : Interaction d) (β : ℝ) (P R : Finset S) :
    commonLeft h β P R 0 = 1 := by simp [commonLeft]


theorem model_zero (h : Interaction d) (β : ℝ) (P R : Finset S) (hg : Supported d Pᶜ G)
    (hη : State η) (hp : η.PosDef) (hh : H.PosDef) (s : ℝ)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    modelMean h β P R G η H s ν 0 = 1 := by
  have he (u : ℝ) : companion h β P R G η H s u 0 = 1 := by
    rw [model_trace h β P R hg]
    dsimp only
    rw [middle_zero hp,match_zero hh _ (left_zero h β P R),
      right_zero,Matrix.mul_one,Matrix.mul_one,neg_zero,mpow,flow_zero,Matrix.one_mul]
    exact (avg_state _ (sqr_state hη (phase_unit (energy_herm _ _) _ _))).2
  simp [modelMean,he]


end Barrier.Multi


