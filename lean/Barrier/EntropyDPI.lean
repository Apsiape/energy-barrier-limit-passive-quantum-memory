import Barrier.EntropySite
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

theorem relEnt_avg (P : Finset S) (hη : η.PosDef) (hH : H.PosDef) :
    QIT.relEnt (averageOut P η) (averageOut P H) ≤ QIT.relEnt η H := by
  induction P using Finset.induction_on with
  | empty => simp [avg_empty]
  | @insert x P hx ih =>
    have : Nonempty (Local d x) := ⟨⟨0,d.pos x⟩⟩
    let e := insertCfg d x
    have hρ := (avg_positive P hη).submatrix e.injective
    have hσ := (avg_positive P hH).submatrix e.injective
    rw [← QIT.relEnt_submatrix (avg_positive _ hη) (avg_positive _ hH) e,
      avg_insert hx,avg_insert hx,split_twirl,split_twirl,
      QIT.relEnt_smul_kronOne (QIT.ptrR_posDef hρ) (QIT.ptrR_posDef hσ)]
    apply (QIT.relEnt_ptrace_le hρ hσ).trans
    rwa [QIT.relEnt_submatrix (avg_positive P hη) (avg_positive P hH)]

def reading (ρ X : Op A) := trace (ρ * X)

theorem log_local (hh : Supported d P H) : Supported d P (QIT.mlog H) := by
  apply support_iff_miss.mpr
  intro x hx a b
  exact (support_iff_miss.mp hh x hx a b).cfc_real Real.log

theorem entropy_local (P : Finset S) (hη : η.PosDef) (hH : H.PosDef) :
    -(reading η (QIT.mlog η)).re ≤
      -(reading (averageOut P η) (QIT.mlog (averageOut P η))).re +
      (reading η (QIT.mlog (averageOut P H) - QIT.mlog H)).re := by
  have h := relEnt_avg P hη hH
  have ha : Supported d Pᶜ (QIT.mlog (averageOut P H)) := log_local (avg_support _ _)
  rw [QIT.relEnt,QIT.relEnt,Matrix.mul_sub,Matrix.mul_sub,trace_sub,trace_sub,
    Complex.sub_re,Complex.sub_re,avg_dual P η (QIT.mlog (averageOut P H)),avg_fixed ha] at h
  rw [reading,reading,reading,Matrix.mul_sub,trace_sub,Complex.sub_re]
  linarith


end Barrier.Multi


