import Barrier.FarStrip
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

theorem exact_pair {B : Block.Circuit d} (hB : B.full.IsHermitian) (hK : Erase P K)
    (hu : B.transform (clock s u (edgePoint t)) ∈ unitary (Alg d))
    (hp : η.PosDef) (hg : State ξ) (hg' : ξ.PosDef)
    (hpq : p.HolderConjugate q) (hp₁ : 1 < p) (hq₁ : 1 < q) (he : 1/q = 1/2-s) :
    ‖stripValue B P η H ξ s u (edgePoint t)‖ ≤
      value p (testInput η (flow B.full (-(s:ℂ))) s) (flow B.full s)
        (rotated K (B.transform (clock s u (edgePoint t))) (petz P H (edgePoint t))) := by
  rw [stripValue,stripFactor,strip_inverse_far hB hu,Circuit.relative]
  have hh := far_pair (U := B.transform (clock s u (edgePoint t))) hK hp (phase_unit hB s u)
    hpq hp₁ (norm_far hg hg' hq₁ he t) H (flow B.full (-(s:ℂ))) (flow B.full s) s t
  rwa [flow_adj hB, map_neg,Complex.conj_ofReal] at hh

end Barrier.Multi


