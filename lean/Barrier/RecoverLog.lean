import Barrier.RecoverBudget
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


theorem recovery_log (hh : Physical μ n periodic loc h R) (hl : Lipschitz periodic loc R ℓ)
    (hs : Budget μ R.card w s b p v) (htrim : Trimmed h)
    (ha : P ⊆ below R ℓ (5*w)) (hd : below R ℓ (45*w) ⊆ Q)
    (hg : Supported d (below R ℓ (60*w))ᶜ G) (hG : G.IsHermitian)
    (hη : State η) (hη' : η.PosDef) (hγ : State ξ) (hγ' : ξ.PosDef)
    (hξ : QIT.mlog ξ = μ.β • energy h + G)
    (he : ‖QIT.mlog η‖ + Real.log 2 ≤ b)
    (hf : ‖QIT.mlog ξ‖ + 2*sizeBound μ R.card ≤ b)
    (hr : Upper P Q η (μ.β • energy h) (exponent s) s (Real.exp r)) :
    -(1-2*s)*QIT.relEnt η ξ/2 - 5 ≤ r := by
  let X := below R ℓ (10*w)
  let Z := (below R ℓ (30*w))ᶜ
  let a := windowSize μ*w
  let e := hs.ready
  let B := circuit hh hl e.wide
  have hf' := hf
  rw [hξ] at hf'
  have hk := interaction_size hh htrim hf'
  have hn : 0 ≤ sizeBound μ R.card :=
    (norm_nonneg _).trans (inside_size hh htrim R)
  have hk' : Sized B b := circuit_size hh hl e.wide htrim
    (by linarith [norm_nonneg (QIT.mlog ξ)])
  have hηb : ‖QIT.mlog η‖ ≤ b := by linarith [Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)]
  have hξb : ‖QIT.mlog ξ‖ ≤ b := by linarith
  have hm := hs.window_mass
  have := window_prob hm.1
  obtain ⟨T,hT,hL,hN⟩ := near_boundary hh hl e hη hη' le_rfl hk.full hm.1 hm.2 hg hG hξ
  have hz : ‖QIT.mlog (averageOut Z T)‖ ≤ b := (hL Z).2.trans he
  have hx : ‖QIT.mlog (averageOut X (averageOut Z T))‖ ≤ b := by
    rw [avg_union]
    exact (hL _).2.trans he
  have h₁ := strip_growth hk' hη hη' hηb hξb hz hx e.low e.high hm.1 hs.size
  have h₂ := model_growth hk hη hη' hηb hG hz hx Z e.low e.high hm.1 hs.size
  have h₃ := first_variation hh hl e hg hG hk hs.large hs.size hs.tail hs.billSmall
    hη hη' hξ hT hs.nonneg hm.1 hs.omitted hs.cover (hL Z).1 hz
  have h₄ := model_zero h μ.β X Z (support_mono hg
    (compl_le_compl (Block.below_mono R ℓ (by omega)))) hη hη' (hL Z).1 s (window a)
  have h₅ := charge_bounded hη hηb hξb hs.large hs.size e.low e.high
  have hd' : -((1-2*s)*QIT.relEnt η ξ+1)-1 ≤
      (deriv (modelMean h μ.β X Z G η (averageOut Z T) s (window a)) 0).re := by
    exact le_trans (le_of_eq (by ring)) h₃
  have h₆ : Supported d (below R ℓ (30*w)) (averageOut Z T) := by
    simpa only [Z,compl_compl] using avg_support Z T
  have h₇ : -((1-2*s)*QIT.relEnt η ξ+1)/2-4 ≤ r := by
    apply reduction h₁ h₂ hs.large hs.nonneg hs.tail hs.omitted hs.cover hs.boundary h₅ h₄ hd' hN
    intro z hz'
    have he' : edgePoint z.im = z := by
      rw [edge_formula]
      apply Complex.ext <;> simp [hz']
    exact he' ▸ far_boundary hh hl e.wide hs.thick ha hd hη' hγ hγ' (hL Z).1 h₆
      e.low hs.strict hr (window a) z.im
  linarith


end Barrier.Multi


