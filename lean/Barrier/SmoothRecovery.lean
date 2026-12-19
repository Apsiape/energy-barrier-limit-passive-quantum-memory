import Barrier.SmoothRemove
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


theorem all_densities (hh : Physical μ n periodic loc h R) (hl : Lipschitz periodic loc R ℓ)
    (hs : Budget μ R.card w s (34*b) p v) (htrim : Trimmed h)
    (ha : P ⊆ below R ℓ (5*w)) (hd : below R ℓ (45*w) ⊆ Q)
    (hg : Supported d (below R ℓ (60*w))ᶜ G) (hG : G.IsHermitian)
    (hη : State η) (hγ : State ξ) (hγ' : ξ.PosDef)
    (hξ : QIT.mlog ξ = μ.β • energy h + G)
    (hb : 10 ≤ b) (hf : ‖QIT.mlog ξ‖ ≤ b) (hn : sizeBound μ R.card ≤ b) :
    ∃ (I : Type) (_ : Fintype I) (J : I → Alg d), Discards P Q J ∧
      Real.exp (-(1-2*s)*QIT.relEnt η ξ/2 - 8) < score J η (μ.β • energy h) s := by
  have ht : 0 ≤ b := by linarith
  have hk := (inside_size hh htrim R).trans hn
  rw [full_inside hh] at hk
  have hc := card_bound hγ hγ' hf
  obtain ⟨hp,he⟩ := dust_log hη ht hc
  have hi := dust_state (δ := dose b) hη (Real.exp_pos _).le (dose_le ht)
  obtain ⟨I,hI,J,hJ,hv⟩ := recovery_witness hh hl hs htrim ha hd hg hG hi hp hγ hγ'
    hξ (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]) (by linarith)
  refine ⟨I,hI,J,hJ,remove_dust hJ hη (energy_herm _ _) hk hc hs.ready.low hs.strict hf hb ?_⟩
  rwa [score,weighted_eq hp]


end Barrier.Multi


