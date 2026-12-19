import Barrier.GrowthCircuit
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

structure InsideSize (h : Interaction d) (β : ℝ) (G : Alg d) (b : ℝ) : Prop where
  full : ‖β • energy h‖ ≤ b
  perturbed : ‖β • energy h + G‖ ≤ b
  localBound : ∀ P, ‖Schatten.inside h β P‖ ≤ b
  localAdd : ∀ P, ‖Schatten.inside h β P + G‖ ≤ b

variable {β : ℝ}

theorem RangeOK.complex_time (h : RangeOK s z) (u : ℝ) :
    |(2*(s:ℂ)*(u*Complex.I+z)).re| ≤ 2 ∧ |(-2*(s:ℂ)*(u*Complex.I+z)).re| ≤ 2 := by
  have he : (2*(s:ℂ)*(u*Complex.I+z)).re = 2*s*z.re := by
    simp [Complex.mul_re]
  rw [neg_mul,neg_mul,Complex.neg_re,abs_neg,he]
  exact ⟨by linarith [h.scaled],by linarith [h.scaled]⟩

theorem right_size (hh : H.IsHermitian) (hg : G.IsHermitian)
    (hb : ‖H‖ ≤ b) (hp : ‖H+G‖ ≤ b) (hz : RangeOK s z) (u : ℝ) :
    Cap (commonRight H G s u z) (4*b) := by
  have h₁ := cap_flow hh hb (hz.complex_time u).1
  have h₂ := cap_flow (hh.add hg) hp hz.shift
  exact ((h₁.mul h₂).mul (cap_unit (phase_unit hh s u))).mono (by linarith)

def joint (h : Interaction d) (β : ℝ) (P R : Finset S) (G : Alg d) (s u : ℝ) (z : ℂ) :=
  commonLeft h β P R z * commonRight (Schatten.inside h β Pᶜ) G s u z

theorem joint_size (hk : InsideSize h β G b) (hg : G.IsHermitian)
    (P R : Finset S) (hz : RangeOK s z) (u : ℝ) :
    Cap (joint h β P R G s u z) (8*b) := by
  have hh (Q : Finset S) : (Schatten.inside h β Q).IsHermitian := energy_herm _ _
  have h₁ := cap_flow (hh Rᶜ) (hk.localBound _) (by linarith [hz.real] : |z.re| ≤ 2)
  have h₂ := cap_flow (hh (Rᶜ ∩ Pᶜ)) (hk.localBound _)
    (by rw [Complex.neg_re,abs_neg]; linarith [hz.real] : |(-z).re| ≤ 2)
  have h₃ := right_size (hh Pᶜ) hg (hk.localBound _) (hk.localAdd _) hz u
  exact ((h₁.mul h₂).mul h₃).mono (by linarith)


end Barrier.Multi


