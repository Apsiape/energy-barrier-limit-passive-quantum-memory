import Barrier.NestedPolylog
noncomputable section
open Matrix TwoD TwoD.B Set MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier.Idle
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
open Complex.HadamardThreeLines

def tilt (P : Finset S) (η : Alg d) (z : ℂ) :=
  mpow η z * mpow (averageOut P η) (-z)

def tiltR (P : Finset S) (η : Alg d) (z : ℂ) :=
  mpow (averageOut P η) (-z) * mpow η z

theorem tilt_adj (P : Finset S) (η : Alg d) (z : ℂ) :
    (tiltR P η z)ᴴ = tilt P η (conj z) := by
  rw [tiltR,tilt,conjTranspose_mul,mpow_adj,mpow_adj,map_neg]

theorem tilt_zero (P : Finset S) (η : Alg d) (hz : z.re = 0) :
    tilt P η z ∈ unitary (Alg d) := by
  apply mul_mem (flow_unitary (log_herm η) hz)
  exact flow_unitary (log_herm _) (by simp [hz])

theorem tilt_half (P : Finset S) (hη : η.PosDef) (hz : z.re = 1/2) :
    averageOut P ((tilt P η z)ᴴ * tilt P η z) = 1 := by
  obtain ⟨t,rfl⟩ : ∃ t, z = edgePoint t := ⟨z.im,Complex.ext hz rfl⟩
  have he : 1-conj (edgePoint t) = edgePoint t := by linear_combination -edge_conj t
  have he' : conj (edgePoint t)-1 = -edgePoint t := by linear_combination edge_conj t
  simpa only [petz,tilt,he,he'] using petz_normal hη P t

theorem hs_preserve (hm : Supported d Pᶜ M) (hw : averageOut P (Wᴴ*W) = 1) :
    hs (W*M) = hs M := by
  unfold hs hsSq
  rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc Mᴴ Wᴴ W,← avg_trace P,
    average_right hm,average_left (support_adj hm),hw,Matrix.mul_one]

end Barrier.Idle


