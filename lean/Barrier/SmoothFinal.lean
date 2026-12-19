import Barrier.SmoothCenter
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

variable {δ : ℝ}


theorem multiplicative (hh : Physical μ n periodic loc h R) (hl : Lipschitz periodic loc R ℓ)
    (hs : Budget μ R.card w s (34*b) p v)
    (ha : P ⊆ below R ℓ (5*w)) (hd : below R ℓ (45*w) ⊆ Q)
    (hg : Supported d (below R ℓ (60*w))ᶜ (QIT.mlog ξ - μ.β • energy h))
    (hη : State η) (hγ : State ξ) (hγ' : ξ.PosDef)
    (hb : 10 ≤ b) (hf : ‖QIT.mlog ξ‖ ≤ b) (hn : sizeBound μ R.card ≤ b) :
    ∃ (I : Type) (_ : Fintype I) (J : I → Alg d), Discards P Q J ∧
      Real.exp (-(1-2*s)*QIT.relEnt η ξ/2 - 8) < score J η (μ.β • energy h) s := by
  obtain ⟨G,hG,hG',he⟩ := active_shift (β := μ.β) hh hg
    ((log_herm ξ).sub (energy_herm h μ.β))
  rw [add_sub_cancel] at he
  obtain ⟨I,hI,J,hJ,hv⟩ := all_densities (active_physical hh) hl hs (trim h R)
    ha hd hG hG' hη hγ hγ' he hb hf hn
  exact ⟨I,hI,J,hJ,by rwa [score_active hh]⟩

theorem weighted_pos (hη : State η) (H : Alg d) (hs : 0 ≤ s) :
    (weighted η H s).PosSemidef :=
  (pp_nonneg hη.1 (by positivity : 0 ≤ 1+2*s)).mul_mul_conjTranspose_same _

theorem score_sq (hη : State η) (K : I → Alg d) (H : Alg d) (hs : 0 ≤ s) :
    score K η H s ^ 2 =
      sn (exponent s/2) (flow H s * Block.act K (weighted η H s) * (flow H s)ᴴ) :=
  value_square (by unfold exponent; positivity) (weighted_pos hη _ hs) _ _


end Barrier.Multi


