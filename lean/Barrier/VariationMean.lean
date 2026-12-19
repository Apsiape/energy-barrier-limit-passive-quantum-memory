import Barrier.VariationPhysical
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


theorem first_variation (hh : Physical μ n periodic loc h R) (hl : Lipschitz periodic loc R ℓ)
    (e : Ready μ R.card w s) (hg : Supported d (below R ℓ (60*w))ᶜ G) (hG : G.IsHermitian)
    (hk : InsideSize h μ.β G b) (hp : 10 ≤ p) (hb : 30*b ≤ p)
    (ht : 16*p*Real.exp (-(windowSize μ*w))*Real.exp 2 ≤ trial p)
    (hy : 2*bill μ R.card w ≤ trial p)
    (hη : State η) (hη' : η.PosDef) (hξ : QIT.mlog ξ = μ.β • energy h + G)
    (hT : Cover (mean η (μ.β • energy h) s law) H c)
    (ha : 0 ≤ windowSize μ*w) (hm : 0 < mass (windowSize μ*w))
    (hcost : tailCost (windowSize μ*w) ≤ trial p/8) (hc : c ≤ trial p/8)
    (hz : (averageOut (below R ℓ (30*w))ᶜ H).PosDef)
    (hlog : ‖QIT.mlog (averageOut (below R ℓ (30*w))ᶜ H)‖ ≤ b) :
    let X := below R ℓ (10*w)
    let Z := (below R ℓ (30*w))ᶜ
    let a := windowSize μ*w
    (-(1-2*s))*QIT.relEnt η ξ - 2 ≤
      (deriv (modelMean h μ.β X Z G η (averageOut Z H) s (window a)) 0).re := by
  intro X Z a
  have := window_prob hm
  let M := averageOut Z H
  let L := leftSlope h μ.β X Z - QIT.mlog M
  have hL : Supported d Zᶜ L :=
    supported_sub (left_local _ _ _ _) (log_local (avg_support Z H))
  have hn : ‖L‖ ≤ p := by
    have he : ‖leftSlope h μ.β X Z‖ ≤ b+b :=
      (norm_sub_le _ _).trans (add_le_add (hk.localBound _) (hk.localBound _))
    apply (norm_sub_le _ _).trans
    have hM : ‖QIT.mlog M‖ ≤ b := hlog
    linarith [norm_nonneg (QIT.mlog M)]
  obtain ⟨hi,hj⟩ := loss_mean hη (energy_herm _ _) hT ha hp hcost hc hz hL hn X
  obtain ⟨hd,he⟩ := model_deriv hη' h μ.β X Z G M s hm 0
  rw [he.deriv]
  apply integral_lower hd hi _ hj
  filter_upwards [window_ae a] with u hu
  exact physical_variation hh hl e hg hG hk hu hp hb ht hy hη hη' hz hξ


end Barrier.Multi


