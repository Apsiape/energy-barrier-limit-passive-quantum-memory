import Barrier.EntropyDPI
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

theorem reading_avg (h : Supported d Pᶜ H) (η : Alg d) :
    reading (averageOut P η) H = reading η H := by
  rw [reading,reading,avg_dual,avg_fixed h]

theorem transfer_zero (P : Finset S) (hh : H.PosDef) (L : Alg d) :
    averageOut P H * transfer P H L 0 = averageOut P (H*L) := by
  have he := transfer_fit P hh L 0
  simpa [mpow] using he.symm

def lossTest (P : Finset S) (H L : Alg d) := transfer P H L 0 - L

theorem loss_center (hh : (averageOut R η).PosDef) (hl : Supported d Rᶜ L)
    (P : Finset S) : reading η (lossTest P (averageOut R η) L) = 0 := by
  let H := averageOut R η
  let X := transfer P H L 0
  have hx : Supported d Rᶜ X := transfer_local P (avg_support R η) hl 0
  have hy : Supported d Pᶜ X := avg_support P _
  rw [lossTest,reading,Matrix.mul_sub,trace_sub]
  change reading η X - reading η L = 0
  rw [← reading_avg hx,← reading_avg hl,← reading_avg hy,reading,transfer_zero P hh,avg_trace]
  exact sub_self _

theorem test_average (hη : State η) (hh : (averageOut R η).PosDef)
    (hl : Supported d Rᶜ L) (P : Finset S) :
    testTrace (transfer P (averageOut R η) L 0) η ≤ ‖L‖^2 := by
  let X := transfer P (averageOut R η) L 0
  have hx : Supported d Rᶜ X := transfer_local P (avg_support R η) hl 0
  have hy : Supported d Pᶜ X := avg_support P _
  have he := transfer_bound P (avg_state R hη) hh L 0
  rw [sqr_average P hy,sqr_average R hx] at he
  exact he


end Barrier.Multi


