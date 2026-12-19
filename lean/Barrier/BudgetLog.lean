import Barrier.BudgetWidth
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

namespace Estimates
open Shell.Rate
variable {Z T₁ x y : ℝ} {j k : ℕ}


theorem logarithmic_budget (hz : minimumVolume μ ≤ Z) (hn : (n:ℝ) ≤ Z) (hw : (w:ℝ) ≤ Z)
    (h₁ : minimumWidth μ ≤ (w:ℝ)) (h₂ : widthCoeff μ*Real.log Z ≤ w)
    (hm : momentCoeff μ*w ≤ m) (hb : 10 ≤ b) (hp : 1020*b ≤ Z) :
    Budget μ n w (1/(2*m)) (34*b) (1020*b) (speed μ) := by
  have h := base_of hz hn hw
  exact h.budget (geometry h₁ hm) (scaled (zero_lt_one.trans_le h.one) h₂)
    (by linarith) (by linarith) (by linarith) hp

theorem log_recovery (hh : Physical μ n periodic loc h R) (hl : Lipschitz periodic loc R ℓ)
    (hz : minimumVolume μ ≤ Z) (hn : (R.card:ℝ) ≤ Z) (hw : (w:ℝ) ≤ Z)
    (h₁ : minimumWidth μ ≤ (w:ℝ)) (h₂ : widthCoeff μ*Real.log Z ≤ w)
    (hm : momentCoeff μ*w ≤ m)
    (h₃ : 1020 * 10 ≤ Z) (h₄ : 1020 * ‖QIT.mlog ξ‖ ≤ Z)
    (h₅ : 1020 * sizeBound μ R.card ≤ Z)
    (ha : P ⊆ below R ℓ (5*w)) (hd : below R ℓ (45*w) ⊆ Q)
    (hg : Supported d (below R ℓ (60*w))ᶜ (QIT.mlog ξ - μ.β • energy h))
    (hη : State η) (hγ : State ξ) (hγ' : ξ.PosDef) :
    let s := 1/(2*m)
    ∃ (I : Type) (_ : Fintype I) (J : I → Alg d), Discards P Q J ∧
      Real.exp (-(1-2*s)*QIT.relEnt η ξ/2 - 8) < score J η (μ.β • energy h) s := by
  let b := max 10 (max ‖QIT.mlog ξ‖ (sizeBound μ R.card))
  have hb : 10 ≤ b := le_max_left _ _
  have hp : 1020*b ≤ Z := by
    unfold b
    rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1020),
      mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1020)]
    exact max_le h₃ (max_le h₄ h₅)
  have ht := logarithmic_budget hz hn hw h₁ h₂ hm hb hp
  have he : max ‖QIT.mlog ξ‖ (sizeBound μ R.card) ≤ b := le_max_right _ _
  exact multiplicative hh hl ht ha hd hg hη hγ hγ' hb (max_le_iff.mp he).1 (max_le_iff.mp he).2

end Estimates

end Barrier.Multi


