import Barrier.TwoNorms
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
open TwoD TwoD.B
namespace Barrier.Thermal
open LightCone
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

open Propagation
variable {h : Interaction d} {P U R : Finset S}
variable {b : Bounds} {r a t q j : ℝ}
variable {μ : Micro} {L : ℕ} {periodic : Bool} {loc : S → Point μ L}


open Schatten
variable {Z : ℕ → Finset S} {X : Alg d}


variable {m : ℕ} {ν : Measure ℝ} {f : ℝ → Alg d} {g : ℝ → ℝ}
variable {k : ℝ → ℂ} {H : Alg d}

variable {y v : ℝ} {h' : Interaction d}

open SquareTrace
variable {K D E Y : Alg d} {G G' : ℝ → Alg d} {Q : Finset S}

namespace Visible
variable {A W J T V M F : Alg d} {e c u : ℝ} {B : Layout}

open Example
variable {C ρ : Alg d} {δ ε : ℝ}

theorem twirl_dual (x : S) (X Y : Alg d) : trace (twirl x X * Y) = trace (X * twirl x Y) := by
  simp only [twirl,Matrix.smul_mul,Matrix.mul_smul,trace_smul,Matrix.sum_mul,Matrix.mul_sum,
    trace_sum]
  rw [Finset.sum_comm]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
  simp only [mul_assoc]
  rw [trace_mul_comm]
  simp only [mul_assoc]

theorem avg_dual (P : Finset S) (X Y : Alg d) :
    trace (averageOut P X * Y) = trace (X * averageOut P Y) := by
  induction P using Finset.induction_on generalizing Y with
  | empty => simp [avg_empty]
  | @insert x P hx ih =>
    rw [avg_insert hx,twirl_dual,ih,avg_twirl,avg_insert hx]

def adjointRecovery (P : Finset S) (C : Alg d) : Alg d →L[ℂ] Alg d :=
  (averageMap d P).comp (((ContinuousLinearMap.mul ℂ (Alg d)).flip C).comp
    (ContinuousLinearMap.mul ℂ (Alg d) Cᴴ))

theorem adjoint_apply (P : Finset S) (C X : Alg d) :
    adjointRecovery P C X = averageOut P (Cᴴ * X * C) := rfl

theorem adjoint_one (P : Finset S) (C : Alg d) :
    adjointRecovery P C 1 = averageOut P (Cᴴ * C) := by rw [adjoint_apply,mul_one]

theorem adjoint_dual (P : Finset S) (C X Y : Alg d) :
    trace (adjointRecovery P C X * Y) = trace (X * (C * averageOut P Y * Cᴴ)) := by
  rw [adjoint_apply,avg_dual]
  simp only [mul_assoc]
  rw [trace_mul_comm]
  simp only [mul_assoc]

theorem adjoint_family (P : Finset S) (C : Alg d) :
    ∃ (α : Type) (_ : Fintype α) (V : α → Alg d),
      (∀ i, ∀ Q, P ⊆ Q → Supported d Q C → Supported d Q (V i)) ∧
      ∀ X, adjointRecovery P C X = pull V X := by
  obtain ⟨α,_,V,hv,he⟩ := average_family d P
  refine ⟨α,inferInstance,fun i => C * V i,fun i _ h hs =>
    support_prod hs (support_mono (hv i) h),fun X => ?_⟩
  rw [adjoint_apply,he]
  simp only [pull,conjTranspose_mul,mul_assoc]

def corrected (P : Finset S) (C : Alg d) : Alg d →L[ℂ] Alg d :=
  (ContinuousLinearMap.mul ℂ (Alg d) (adjointRecovery P C 1)⁻¹).comp (adjointRecovery P C)

theorem corrected_apply (P : Finset S) (C X : Alg d) :
    corrected P C X = (adjointRecovery P C 1)⁻¹ * adjointRecovery P C X := rfl

theorem normalizer_unit (he : ε < 1) (h : Close ε (averageOut P (Cᴴ*C)) 1) :
    IsUnit (adjointRecovery P C 1) := by
  rw [adjoint_one]
  exact ((IsStrictlyPositive.smul (sub_pos.mpr he)
    (isStrictlyPositive_one (A := Alg d))).of_le h.1).isUnit

theorem corrected_one (hu : IsUnit (adjointRecovery P C 1)) :
    corrected P C 1 = 1 := inv_l hu

theorem corrected_range (hu : IsUnit (adjointRecovery P C 1)) (X : Alg d) :
    Supported d Pᶜ (corrected P C X) :=
  support_prod (supported_inverse (avg_support P _) hu) (avg_support P _)

end Visible
end Barrier.Thermal


