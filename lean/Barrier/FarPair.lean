import Barrier.FarNorm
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

theorem far_pair {U V Y : Alg d} (hK : Erase P K) (hp : η.PosDef)
    (hv : V ∈ unitary (Alg d)) (hpq : p.HolderConjugate q) (hp₁ : 1 < p)
    (hy : sn q Y ≤ 1) (H G W : Alg d) (s t : ℝ) :
    ‖sample P η V H (Gᴴ*U) (Uᴴ*Wᴴ*Y*V) s (edgePoint t)‖ ≤
      value p (testInput η G s) W (rotated K U (petz P H (edgePoint t))) := by
  have := config_ne d
  let L := petz P H (edgePoint t)
  let D := family K (W*U*L) (Uᴴ*G*inputRoot η s)
  have he := row_holder hpq hp₁ D (hK.coiso hp hv s t) hy
  unfold D at he
  rw [hK.pair,family_gram,tilted_input,input_gram] at he
  simp only [sample,L,testInput,value,Matrix.mul_assoc]
    at he ⊢
  exact he

end Barrier.Multi


