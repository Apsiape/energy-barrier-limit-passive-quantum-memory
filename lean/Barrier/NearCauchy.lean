import Barrier.NearTrace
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

theorem test_split (ρ : Op A) (s t : ℝ) :
    mpow ρ (1+2*(s:ℂ)*(t*Complex.I)) = tilted ρ s t * mpow ρ (1/2) := by
  rw [tilted,← mpow_add]
  congr 1
  ring

theorem weighted_cs (h : State ρ) (hp : ρ.PosDef) (X Y : Op A) (s t : ℝ) :
    ‖trace (mpow ρ (1+2*(s:ℂ)*(t*Complex.I))*X*Y)‖ ≤
      Real.sqrt (trace (sqr ρ X)).re * ‖Y‖ := by
  have ht : hs (tilted ρ s t) = 1 := by
    unfold hs hsSq
    rw [trace_mul_comm,tilted_gram hp,h.2,Complex.one_re,Real.sqrt_one]
  have hx : hs (mpow ρ (1/2) * X) = Real.sqrt (trace (sqr ρ X)).re := by
    have he : (mpow ρ (1/2))ᴴ * mpow ρ (1/2) = ρ := by
      rw [mpow_adj,← mpow_add,show conj (1/2:ℂ)+1/2=1 by norm_num [map_ofNat],mpow_one hp]
    unfold hs hsSq
    rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (mpow ρ (1/2))ᴴ,he,
      ← Matrix.mul_assoc]
    rfl
  rw [test_split,Matrix.mul_assoc (tilted _ _ _),Matrix.mul_assoc (tilted _ _ _),trace_mul_comm]
  apply (Kim.cs _ _).trans
  rw [ht,mul_one]
  exact (hs_right _ _).trans_eq (by rw [hx])

end Barrier.Multi


