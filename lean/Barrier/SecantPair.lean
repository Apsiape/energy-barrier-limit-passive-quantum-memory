import Barrier.EntropySecant
noncomputable section
open Matrix TwoD TwoD.B Set MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier.Nested
open Multi
open SquareTrace Schatten
set_option linter.unusedSectionVars false
variable {A B D : Type} [Fintype A] [Fintype B] [Fintype D]
  [DecidableEq A] [DecidableEq B] [DecidableEq D]
variable {ρ σ τ X Y T U V : Op A} {a b c u v s t p q r : ℝ}
variable {f g : ℝ → Op A}

open Block Propagation
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
variable {H η ξ : Alg d} {B₀ : Block.Circuit d} {m : ℝ} {k : ℕ}

open Thermal Thermal.Visible
open scoped ComplexConjugate
variable {I : Type} [Fintype I] {P Q R : Finset S} {z : ℂ}
variable {J K : I → Alg d} {W G L M N : Alg d}

open Example
variable {Φ Ψ : ChannelSpace d}

theorem flow_gram (hx : X.IsHermitian) (t : ℝ) :
    (flow X (edgePoint t))ᴴ * flow X (edgePoint t) = NormedSpace.exp X := by
  rw [flow_adj hx,← flow_add,edge_conj,flow,one_smul]

theorem pair_gram (hx : X.IsHermitian) (hy : Y.IsHermitian) (t : ℝ) :
    hsSq (flow X (edgePoint t)*flow Y (edgePoint t)) =
      (trace (NormedSpace.exp X * NormedSpace.exp Y)).re := by
  have hu : flow Y (edgePoint t) * (flow Y (edgePoint t))ᴴ = NormedSpace.exp Y := by
    rw [flow_adj hy,← flow_add,add_comm,edge_conj,flow,one_smul]
  rw [hsSq,conjTranspose_mul,← Matrix.mul_assoc,
    Matrix.mul_assoc (flow Y (edgePoint t))ᴴ (flow X (edgePoint t))ᴴ (flow X (edgePoint t)),
    flow_gram hx,Matrix.mul_assoc,trace_mul_comm,Matrix.mul_assoc,hu]

theorem pair_entropy (h : State ρ) (hp : ρ.PosDef) (hx : X.IsHermitian) (hy : Y.IsHermitian)
    (hn : (trace (NormedSpace.exp X * NormedSpace.exp Y)).re ≤ 1) :
    (trace (ρ * (-QIT.mlog ρ + (X+Y)))).re ≤ 0 :=
  two_factor h hp hx hy fun t => (pair_gram hx hy t).trans_le hn

end Barrier.Nested


