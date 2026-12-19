import Barrier.NearTransfer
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

theorem avg_product (hL : Supported d Pᶜ L) (hM : Supported d Pᶜ M) (N : Alg d) :
    trace (L*N*M) = trace (L*averageOut P N*M) := by
  rw [← avg_trace P (L*N*M),average_right hM,average_left hL]

theorem collapse (hA : Supported d Pᶜ A₁) (hR : Supported d Pᶜ A₂)
    (L M : Alg d) :
    trace (A₁*averageOut P M*L*A₂) = trace (M*averageOut P L*A₂*A₁) := by
  rw [avg_product (support_prod hA (avg_support P M)) hR]
  simp only [Matrix.mul_assoc]
  rw [trace_mul_comm A₁]
  simp only [Matrix.mul_assoc]
  rw [avg_dual,avg_fixed (support_prod (avg_support P L) (support_prod hR hA))]

theorem sampled (η W H F L : Alg d) (hR : Supported d Pᶜ A₂) (s t : ℝ) :
    sample P η W H F (L*A₂) s (t*Complex.I) =
      trace (mpow η (1+2*(s:ℂ)*(t*Complex.I)) * F * transfer P H L t *
        (A₂ * mpow (localState η W P) (-(t*Complex.I)) * Wᴴ)) := by
  have ha := power_support (avg_support P (sqr η W)) (-((t:ℂ)*Complex.I))
  rw [sample,localState,← Matrix.mul_assoc _ L,Matrix.mul_assoc (_ * averageOut _ _) _ L,
    collapse ha hR]
  simp only [Matrix.mul_assoc]
  rw [trace_mul_comm Wᴴ]
  simp only [transfer,Matrix.mul_assoc]

theorem transfer_local (P : Finset S) (hH : Supported d Rᶜ H) (hL : Supported d Rᶜ L)
    (t : ℝ) : Supported d Rᶜ (transfer P H L t) :=
  avg_inside _ (support_prod (support_adj (petz_support hH _ _)) hL)

end Barrier.Multi


