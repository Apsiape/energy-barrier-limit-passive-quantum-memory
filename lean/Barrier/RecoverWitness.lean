import Barrier.RecoverLog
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

variable {β : ℝ}

theorem recovery_witness (hh : Physical μ n periodic loc h R) (hl : Lipschitz periodic loc R ℓ)
    (hs : Budget μ R.card w s b p v) (htrim : Trimmed h)
    (ha : P ⊆ below R ℓ (5*w)) (hd : below R ℓ (45*w) ⊆ Q)
    (hg : Supported d (below R ℓ (60*w))ᶜ G) (hG : G.IsHermitian)
    (hη : State η) (hη' : η.PosDef) (hγ : State ξ) (hγ' : ξ.PosDef)
    (hξ : QIT.mlog ξ = μ.β • energy h + G)
    (he : ‖QIT.mlog η‖ + Real.log 2 ≤ b)
    (hf : ‖QIT.mlog ξ‖ + 2*sizeBound μ R.card ≤ b) :
    let K := μ.β • energy h
    ∃ (I : Type) (_ : Fintype I) (J : I → Alg d), Discards P Q J ∧
      Real.exp (-(1-2*s)*QIT.relEnt η ξ/2 - 6) <
        value (exponent s) (testInput η (flow K (-(s:ℂ))) s) (flow K s) J := by
  intro K
  by_contra! hnone
  have hu : Upper P Q η K (exponent s) s
      (Real.exp (-(1-2*s)*QIT.relEnt η ξ/2 - 6)) := by
    intro I hI J hJ
    exact hnone I hI J hJ
  have he' := recovery_log hh hl hs htrim ha hd hg hG hη hη' hγ hγ' hξ he hf hu
  linarith


end Barrier.Multi


