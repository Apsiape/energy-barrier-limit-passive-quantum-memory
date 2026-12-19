import Barrier.VariationProduct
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


theorem reading_add (ρ X Y : Op A) : reading ρ (X+Y) = reading ρ X + reading ρ Y := by
  rw [reading,Matrix.mul_add,trace_add]
  rfl

theorem reading_sub (ρ X Y : Op A) : reading ρ (X-Y) = reading ρ X - reading ρ Y := by
  rw [reading,Matrix.mul_sub,trace_sub]
  rfl

theorem reading_rotate (hu : U ∈ unitary (Op A)) (ρ X : Op A) :
    reading (sqr ρ U) (sqr X U) = reading ρ X := by
  rw [reading,sqr,sqr,← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc (Uᴴ*ρ),
    show U * Uᴴ = 1 from hu.2,Matrix.mul_one,trace_mul_comm,← Matrix.mul_assoc,
    ← Matrix.mul_assoc,show U * Uᴴ = 1 from hu.2,Matrix.one_mul,reading]

theorem entropy_rotate (hu : U ∈ unitary (Op A)) (hp : ρ.PosDef) :
    reading (sqr ρ U) (QIT.mlog (sqr ρ U)) = reading ρ (QIT.mlog ρ) := by
  have he := QIT.mlog_unitary_conj ⟨Uᴴ,adj_unitary hu⟩ hp
  simp only [star_eq_conjTranspose,conjTranspose_conjTranspose] at he
  exact (congrArg (reading (sqr ρ U)) he).trans (reading_rotate hu _ _)

theorem charge_id (hh : H.IsHermitian) (hξ : QIT.mlog ξ = H + G) (η : Alg d) (s u : ℝ) :
    let V := sqr η (phase H s u)
    (2*(s:ℂ)*reading η (QIT.mlog η-H)).re + (reading V (rightSlope H G s u)).re -
      (reading η (QIT.mlog η)).re = -(1-2*s)*QIT.relEnt η ξ := by
  intro V
  rw [rightSlope,reading_rotate (phase_unit hh s u),fullSlope,reading_add,reading_sub,
    QIT.relEnt,hξ]
  simp only [reading,Matrix.mul_smul,trace_smul,smul_eq_mul,Matrix.mul_sub,trace_sub,
    Complex.mul_re,Complex.add_re,Complex.sub_re,Complex.mul_im,Complex.sub_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.one_im,Complex.one_re]
  norm_num
  ring


end Barrier.Multi


