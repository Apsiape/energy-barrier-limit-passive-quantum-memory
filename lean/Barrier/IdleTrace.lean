import Barrier.IdleInterpolation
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

def form (η ξ W : Alg d) (p : ℝ) :=
  (trace ((Wᴴ * positivePower η p * W) * positivePower ξ (1-p))).re

theorem gram_herm (X : Op A) (s : ℝ) : (mpow X s)ᴴ = mpow X s := by
  rw [mpow_adj,Complex.conj_ofReal]

theorem gram_real [Nonempty A] (hx : X.PosDef) (s : ℝ) :
    mpow X s * mpow X s = positivePower X (2*s) := by
  rw [← mpow_add,pp_flow hx,mpow]
  push_cast
  rw [two_mul]

theorem pair_form (hη : η.PosDef) (hξ : ξ.PosDef) (W : Alg d) (s : ℝ) :
    hsSq (mpow η s * W * mpow ξ (1/2-(s:ℂ))) = form η ξ W (2*s) := by
  have := config_ne d
  rw [show (1/2:ℂ)-(s:ℂ) = ↑(1/2-s:ℝ) by push_cast; rfl,hsSq,conjTranspose_mul,
    conjTranspose_mul,gram_herm,gram_herm]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (mpow η _) (mpow η _),gram_real hη,
    trace_mul_comm (mpow ξ _),Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_assoc,
    gram_real hξ,show 2*(1/2-s) = 1-2*s by ring,form]
  simp only [Matrix.mul_assoc]

theorem faithful (hη : η.PosDef) (hξ : ξ.PosDef) (hw : Supported d Pᶜ W)
    (hp : p ∈ Icc (0:ℝ) 1) :
    form η ξ W p ≤ form (averageOut P η) (averageOut P ξ) W p := by
  have ht := pair_transport hη hξ hw (s := p/2) (by constructor <;> linarith [hp.1,hp.2])
  rwa [pair_form hη hξ,pair_form (avg_positive _ hη) (avg_positive _ hξ),
    show 2*(p/2) = p by ring] at ht

end Barrier.Idle


