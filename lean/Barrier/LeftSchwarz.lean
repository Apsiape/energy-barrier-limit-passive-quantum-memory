import Barrier.AverageDual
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

/-- The residual square for the left correction yields a weighted
Schwarz inequality directly, without estimating the inverse on its own. -/
theorem left_schwarz (hu : IsUnit (adjointRecovery P C 1)) (X : Alg d) :
    (corrected P C X)ᴴ * adjointRecovery P C 1 * corrected P C X ≤
      adjointRecovery P C (Xᴴ * X) := by
  obtain ⟨α,_,V,_,hv⟩ := adjoint_family P C
  let Y := corrected P C X
  have hY : pull V 1 * Y = pull V X := by
    rw [← hv,← hv,show Y = _ from corrected_apply P C X,← mul_assoc,inv_r hu,one_mul]
  have hs : 0 ≤ ∑ j, (X * V j - V j * Y)ᴴ * (X * V j - V j * Y) :=
    Finset.sum_nonneg fun j _ => (posSemidef_conjTranspose_mul_self _).nonneg
  have hh : (pull V 1)ᴴ = pull V 1 := by rw [pull_adj,conjTranspose_one]
  rw [square_residual,← hY,conjTranspose_mul,hh,← mul_assoc,sub_add_cancel] at hs
  rw [hv,hv]
  exact sub_nonneg.mp hs

theorem corrected_schwarz (he : ε < 1) (h : Close ε (averageOut P (Cᴴ*C)) 1) (X : Alg d) :
    (1-ε) • ((corrected P C X)ᴴ * corrected P C X) ≤ adjointRecovery P C (Xᴴ * X) := by
  have hl := amp_mono (corrected P C X)ᴴ h.1
  rw [conjTranspose_conjTranspose,Matrix.mul_smul,mul_one,Matrix.smul_mul] at hl
  have hr := left_schwarz (normalizer_unit he h) X
  rw [adjoint_one] at hr
  exact hl.trans hr

theorem corrected_bound (he : ε < 1) (h : Close ε (averageOut P (Cᴴ*C)) 1) (X : Alg d) :
    (1-ε) • ((corrected P C X)ᴴ * corrected P C X) ≤ (‖X‖^2 * (1+ε)) • (1 : Alg d) := by
  obtain ⟨α,_,V,_,hv⟩ := adjoint_family P C
  apply (corrected_schwarz he h X).trans
  rw [hv]
  apply (pull_mono V (gram_bound X ‖X‖ le_rfl)).trans
  rw [pull_smul,← hv,adjoint_one,mul_smul]
  exact smul_le_smul_of_nonneg_left h.2 (sq_nonneg _)

end Visible
end Barrier.Thermal


