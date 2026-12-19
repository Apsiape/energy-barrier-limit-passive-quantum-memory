import Barrier.VariationSides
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

variable {β : ℝ}


theorem scaled_power (hp : ρ.PosDef) (z : ℂ) :
    HasDerivAt (fun w : ℂ => mpow ρ (1+z*w)) (z • (ρ * QIT.mlog ρ)) 0 := by
  have he := (linear_flow (QIT.mlog ρ) z).const_mul ρ
  rw [Matrix.mul_smul] at he
  simp only [mpow_add,mpow_one hp]
  exact he

theorem pulse_slope (H : Alg d) (s u : ℝ) :
    HasDerivAt (pulse H s u) ((-2*(s:ℂ)) • (H * phase H s u)) 0 := by
  have he := (linear_flow H (-2*s)).mul_const (phase H s u)
  rw [Matrix.smul_mul] at he
  have hd : pulse H s u = fun z => flow H (-2*(s:ℂ)*z) * phase H s u := by
    funext z
    rw [pulse,add_comm,mul_add,flow_add]
    simp [Block.phase,mul_assoc]
  rw [hd]
  exact he

def middleSlope (P : Finset S) (η H : Alg d) (s u : ℝ) :=
  averageOut P ((2*(s:ℂ)) • sqr (η * (QIT.mlog η-H)) (phase H s u))

theorem middle_slope (hp : η.PosDef) (P : Finset S) (H : Alg d) (s u : ℝ) :
    HasDerivAt (middle P η H s u) (middleSlope P η H s u) 0 := by
  have hd := ((scaled_power hp (2*s)).const_mul (phase H s u)ᴴ).mul (pulse_slope H s u)
  rw [pulse_zero,mul_zero,add_zero,mpow_one hp] at hd
  have he := (averageMap d P).hasFDerivAt.comp_hasDerivAt _ hd
  convert! he using 1
  simp only [middleSlope,avg_apply,sqr,Matrix.mul_smul,Matrix.smul_mul,neg_mul,neg_smul,
    Matrix.mul_sub,Matrix.sub_mul,smul_sub,Matrix.mul_assoc,Matrix.mul_neg]
  simp only [sub_eq_add_neg]

theorem middle_trace (hh : H.IsHermitian) (P : Finset S) (η : Alg d) (s u : ℝ) :
    trace (middleSlope P η H s u) = 2*(s:ℂ)*reading η (QIT.mlog η-H) := by
  rw [middleSlope,avg_trace,trace_smul,smul_eq_mul,sqr,trace_mul_comm,← Matrix.mul_assoc,
    show phase H s u * (phase H s u)ᴴ = 1 from (phase_unit hh s u).2,Matrix.one_mul,reading]


end Barrier.Multi


