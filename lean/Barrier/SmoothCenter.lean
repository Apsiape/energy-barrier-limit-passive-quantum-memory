import Barrier.SmoothRecovery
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

variable {δ : ℝ}


theorem transport_eq (K : I → Alg d) (H W : Alg d) (z : ℂ) :
    transport K (flow W (-z)) (flow W z) H = Block.act (fun i => cKick W z (K i)) H := by
  simp only [transport,Block.act,Matrix.mul_sum,Matrix.sum_mul,cKick,conjTranspose_mul,
    Matrix.mul_assoc]

theorem score_eq (K : I → Alg d) (η H : Alg d) (s : ℝ) :
    score K η H s = sn (exponent s) (CFC.sqrt
      (Block.act (fun i => cKick H s (K i)) (positivePower η (1+2*s)))) := by
  rw [← transport_eq]
  rfl

theorem vacant (hh : Supported d ∅ H) (W : Alg d) : Commute H W :=
  commute_outside hh (support_iff_miss.mpr fun x hx => False.elim (hx (by simp)))

theorem score_active (hh : Physical μ n periodic loc h R)
    (K : I → Alg d) (η : Alg d) (s : ℝ) :
    score K η (μ.β • energy h) s = score K η (μ.β • energy (active h R)) s := by
  let C := Schatten.inside h μ.β ∅
  have hc : Supported d ∅ C := inside_support _ _ _
  have he : μ.β • energy h = μ.β • energy (active h R) + C := by
    rw [active_center,centered,full_inside hh]
    exact (sub_add_cancel _ _).symm
  rw [score_eq,score_eq,he]
  simp only [cKick_detach (vacant hc _).symm (vacant hc _)]


end Barrier.Multi


