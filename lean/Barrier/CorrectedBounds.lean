import Barrier.LeftSchwarz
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

theorem mass_mono {X Y Z : Op ι} (h : X ≤ Y) (hz : 0 ≤ Z) :
    (trace (X*Z)).re ≤ (trace (Y*Z)).re := by
  have he := trace_mul_pos (sub_nonneg.mpr h) hz
  rwa [Matrix.sub_mul,trace_sub,Complex.sub_re,sub_nonneg] at he

theorem hs_weight [Nonempty ι] {ρ : Op ι} (hρ : ρ.PosDef) (X : Op ι) :
    hs (X * half ρ) ^ 2 = (trace (Xᴴ * X * ρ)).re := by
  rw [hs_sq,hsSq,conjTranspose_mul,mul_assoc,trace_mul_comm,
    mul_assoc,mul_assoc X,half,half_factor hρ,mul_assoc]

theorem corrected_weight (he : ε < 1) (h : Close ε (averageOut P (Cᴴ*C)) 1)
    (hρ : ρ.PosDef) (hp : Close δ (C * averageOut P ρ * Cᴴ) ρ) (X : Alg d) :
    (1-ε) * hs (corrected P C X * half ρ) ^ 2 ≤ (1+δ) * hs (X * half ρ) ^ 2 := by
  have : Nonempty (Config d) := config_ne d
  have hl := mass_mono (corrected_schwarz he h X) hρ.posSemidef.nonneg
  have hr := mass_mono hp.2 (posSemidef_conjTranspose_mul_self X).nonneg
  rw [Matrix.smul_mul,trace_smul,adjoint_dual] at hl
  rw [trace_mul_comm,trace_mul_comm ((1+δ) • ρ),Matrix.mul_smul,trace_smul] at hr
  rw [hs_weight hρ,hs_weight hρ]
  simpa only [Complex.real_smul,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero] using hl.trans hr

theorem corrected_op (hε : 0 ≤ ε) (he : ε < 1) (h : Close ε (averageOut P (Cᴴ*C)) 1) (X : Alg d) :
    (1-ε) * ‖corrected P C X‖^2 ≤ (1+ε)*‖X‖^2 := by
  have h₀ := sub_pos.mpr he
  have h₁ := corrected_bound he h X
  have h₂ := smul_le_smul_of_nonneg_left h₁ (inv_nonneg.mpr h₀.le)
  rw [inv_smul_smul₀ h₀.ne',smul_smul,← Algebra.algebraMap_eq_smul_one] at h₂
  have ht := (CStarAlgebra.norm_le_iff_le_algebraMap _
    (show 0 ≤ (1-ε)⁻¹ * (‖X‖^2*(1+ε)) by positivity)
    (posSemidef_conjTranspose_mul_self (corrected P C X)).nonneg).mpr h₂
  rw [Matrix.l2_opNorm_conjTranspose_mul_self,← pow_two,le_inv_mul_iff₀ h₀,mul_comm _ (1+ε)] at ht
  exact ht

end Visible
end Barrier.Thermal


