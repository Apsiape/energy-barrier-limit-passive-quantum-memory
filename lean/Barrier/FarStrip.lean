import Barrier.FarPair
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

def clock (s u : ℝ) (z : ℂ) : ℂ := Circuit.point s u - 2*s*z

theorem clock_far (s u t : ℝ) :
    clock s u (edgePoint t) = (((-2*s*(u+t):ℝ):ℂ)*Complex.I) := by
  rw [edge_formula]
  unfold clock Circuit.point
  push_cast
  ring

theorem clock_near (s u t : ℝ) :
    clock s u (t*Complex.I) = Circuit.point s (u+t) := by
  unfold clock Circuit.point
  push_cast
  ring

def stripInverse (B : Block.Circuit d) (s u : ℝ) (z : ℂ) :=
  B.error (clock s u z) * flow B.full (-(clock s u z - s))

def stripFactor (B : Block.Circuit d) (γ : Alg d) (s u : ℝ) (z : ℂ) :=
  stripInverse B s u z * mpow γ ((1-2*(s:ℂ))*z) * phase B.full s u

def stripValue (B : Block.Circuit d) (P : Finset S) (η H γ : Alg d) (s u : ℝ) (z : ℂ) :=
  sample P η (phase B.full s u) H (B.relative s (clock s u z))
    (stripFactor B γ s u z) s z

theorem strip_inverse (B : Block.Circuit d) (s u : ℝ) (z : ℂ) :
    B.relative s (clock s u z)*stripInverse B s u z = 1 :=
  B.right_inverse _ _

theorem strip_inverse_far {B : Block.Circuit d} (hh : B.full.IsHermitian)
    (hu : B.transform (clock s u z) ∈ unitary (Alg d)) :
    stripInverse B s u z = (B.transform (clock s u z))ᴴ * (flow B.full s)ᴴ := by
  have := config_ne d
  let V := B.transform (clock s u z)
  have he : (Vᴴ*(flow B.full s)ᴴ)*B.relative s (clock s u z) = 1 := by
    rw [real_flow_adj hh,Circuit.relative,Matrix.mul_assoc,← Matrix.mul_assoc (flow B.full s),
      Block.flow_cancel,one_mul]
    exact hu.1
  calc
    _ = (Vᴴ*(flow B.full s)ᴴ)*B.relative s (clock s u z)*stripInverse B s u z := by
      rw [he,one_mul]
    _ = _ := by rw [Matrix.mul_assoc,strip_inverse,Matrix.mul_one]

end Barrier.Multi


