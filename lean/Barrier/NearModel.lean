import Barrier.NearBoundary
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

def commonLeft (h : Interaction d) (β : ℝ) (P R : Finset S) (z : ℂ) :=
  flow (Schatten.inside h β Rᶜ) z * flow (Schatten.inside h β (Rᶜ ∩ Pᶜ)) (-z)

def commonRight (K G : Alg d) (s u : ℝ) (z : ℂ) :=
  flow K (2*(s:ℂ)*(u*Complex.I+z)) * flow (K+G) ((1-2*(s:ℂ))*z) * phase K s u

def companion (h : Interaction d) (β : ℝ) (P R : Finset S) (G η H : Alg d)
    (s u : ℝ) (z : ℂ) :=
  let K := β • energy h
  sample P η (phase K s u) H (flow K (-2*(s:ℂ)*(u*Complex.I+z)))
    (commonLeft h β P R z * commonRight (Schatten.inside h β Pᶜ) G s u z) s z

theorem left_near (h : Interaction d) (β : ℝ) (P R : Finset S) (t : ℝ) :
    commonLeft h β P R (t*Complex.I) = first h β P R t := by
  rw [commonLeft,first,travel_star (show (Schatten.inside h β Rᶜ).IsHermitian from energy_herm _ _),travel_flow,flow_neg]

theorem right_near (hh : H.IsHermitian) (hg : G.IsHermitian) (s u t : ℝ) :
    commonRight H G s u (t*Complex.I) = (shifts H G s u t)ᴴ := by
  rw [shifts_adj hh hg,commonRight,Block.phase]
  push_cast
  simp only [add_mul,mul_assoc]

theorem companion_near (h : Interaction d) (β : ℝ) (P R : Finset S) (hg : G.IsHermitian)
    (η H : Alg d) (s u t : ℝ) :
    companion h β P R G η H s u (t*Complex.I) =
      sample P η (phase (β • energy h) s u) H (phase (β • energy h) s (u+t))
        (first h β P R t * (shifts (Schatten.inside h β Pᶜ) G s u t)ᴴ) s (t*Complex.I) := by
  rw [companion,left_near,right_near (show (Schatten.inside h β Pᶜ).IsHermitian from energy_herm _ _) hg]
  simp only [Block.phase,Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_neg,Complex.ofReal_ofNat,
    add_mul,mul_assoc]

end Barrier.Multi


