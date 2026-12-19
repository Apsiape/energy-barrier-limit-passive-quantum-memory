import Barrier.GaussTrace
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

def modelMean (h : Interaction d) (β : ℝ) (P R : Finset S) (G η H : Alg d)
    (s : ℝ) (ν : Measure ℝ) (z : ℂ) :=
  ∫ u, companion h β P R G η H s u z ∂ν

theorem model_bound (h : Interaction d) (β : ℝ) (P R : Finset S) (hη : State η)
    (hp : η.PosDef) (hg : Supported d Pᶜ G) (hG : G.IsHermitian) (hc : 0 ≤ c)
    (he : Cover (mean η (β • energy h) s law) ξ c) (hh : (averageOut R ξ).PosDef)
    (a t : ℝ) :
    ‖modelMean h β P R G η (averageOut R ξ) s (window a) (t*Complex.I)‖ ≤
      (mass a)⁻¹ * (Real.exp (t^2) * (1+c)) := by
  have := config_ne d
  have hl := first_support h β P R t
  have hu := first_unitary h β P R t
  apply shift_trace hη (energy_herm _ _) he hc
    (transfer_test he.density hh hl hu P t) a t
  intro x _
  have hj : (Schatten.inside h β Pᶜ).IsHermitian := energy_herm _ _
  rw [companion_near _ _ _ _ hG]
  apply (sampled_bound hη hp (phase_unit (energy_herm _ _) s x) _ _ _
    (shifts_support (inside_support _ _ _) hg _ _ _) _ _).trans
  rw [CStarRing.norm_of_mem_unitary (shifts_unitary hj hG s x t),mul_one]
  exact le_rfl

theorem window_diff (ha : 0 < mass a) {φ ψ : ℝ → ℂ}
    (hi : Integrable φ (window a)) (hj : Integrable ψ (window a))
    (he : ∀ x, |x| ≤ a → ‖φ x - ψ x‖ ≤ r) :
    ‖(∫ x, φ x ∂window a) - (∫ x, ψ x ∂window a)‖ ≤ r := by
  have := window_prob ha
  rw [← integral_sub hi hj]
  apply (norm_integral_le_of_norm_le_const (μ := window a) ((window_ae a).mono he)).trans_eq
  simp


end Barrier.Multi


