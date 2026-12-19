import Barrier.FarPowers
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

def family (K : I → Alg d) (L R : Alg d) (i : I) := L * K i * R

theorem Erase.bridge (hk : Erase P K) (L R M N : Alg d) :
    (∑ i, family K L R i * (family K M N i)ᴴ) =
      L*averageOut P (R*Nᴴ)*Mᴴ := by
  rw [← hk.act]
  simp only [family,pushState,conjTranspose_mul,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_assoc]

theorem Erase.unit (hk : Erase P K) (h : L*averageOut P (M*Mᴴ)*Lᴴ = 1) :
    rowSq (family K L M) = 1 := (hk.bridge _ _ _ _).trans h

def rotated (K : I → Alg d) (U L : Alg d) := fun i => Block.rotate U (L*K i)

theorem family_gram (K : I → Alg d) (G W U L M : Alg d) :
    rowSq (family K (G*U*L) (Uᴴ*W*M)) =
      G * Block.act (rotated K U L) (W*(M*Mᴴ)*Wᴴ) * Gᴴ := by
  simp only [rowSq,Block.act,Matrix.mul_sum,Matrix.sum_mul,family,rotated,Block.rotate,
    conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]

theorem Erase.pair (hk : Erase P K) (U V G W L M N X Y : Alg d) :
    trace ((∑ i, family K (V*X) (Vᴴ*N) i * (family K (G*U*L) (Uᴴ*W*M) i)ᴴ) * Y) =
      trace (X * averageOut P (Vᴴ*(N*Mᴴ)*Wᴴ*U) * Lᴴ * (Uᴴ*Gᴴ*Y*V)) := by
  rw [hk.bridge]
  simp only [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
  rw [trace_mul_comm V]
  simp only [Matrix.mul_assoc]

end Barrier.Multi


