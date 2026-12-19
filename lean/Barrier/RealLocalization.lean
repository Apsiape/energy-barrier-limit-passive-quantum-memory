import Barrier.WeightedShell
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
open TwoD TwoD.B
namespace Barrier.LightCone
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

open Propagation
variable {h : Interaction d} {P U R : Finset S}
variable {b : Bounds} {r a t q j : ℝ}
variable {μ : Micro} {L : ℕ} {periodic : Bool} {loc : S → Point μ L}


open Schatten
variable {Z : ℕ → Finset S} {X : Alg d}



def frontCost (b : Bounds) (P : Finset S) (q : ℝ) :=
  1 + 4*Real.exp q * (2*(b.d₀:ℝ)^2*P.card)

theorem speed_nonneg (b : Bounds) (q r : ℝ) : 0 ≤ speed b q r := by
  have hb := zero_le_one.trans b.hJ
  unfold speed
  positivity

/-- Real-time localization in any dimension. The same shells work at
every finite nonnegative rate, including with an inactive reference. -/
theorem real_localization (hl : Physical μ L periodic loc h R) (hp : P ⊆ R)
    (hne : P.Nonempty) (hx : Supported d P X) (t : ℝ) :
    let Z := balls periodic loc R P
    let Y := LightCone.evolve (μ.β • energy h) X t
    let b := uniformBounds μ
    (∀ n, Supported d (Z n) (shell Z Y n)) ∧
      (∑ n ∈ Finset.range (L+1), shell Z Y n = Y) ∧
      ∀ q : ℝ, 0 ≤ q → shellCost Z Y q L ≤
        frontCost b P q * Real.exp (speed b (q+1) μ.r * |t|) * ‖X‖ := by
  intro Z Y b
  have hY := physical_shell hl hp hne hx t
  refine ⟨hY.1,hY.2,fun q hq => ?_⟩
  let v := speed b (q+1) μ.r
  have hv : 0 ≤ v := speed_nonneg _ _ _
  let C := 2*(μ.dim:ℝ)^2 * P.card * ‖X‖ * Real.exp (v*|t|)
  have ht (j : ℕ) : ‖Y-truncate Z j Y‖ ≤ C * Real.exp (-(q+1)*j) := by
    apply (physical_time hl hp (show 0 ≤ q+1 by positivity) hx (Nat.cast_nonneg j) t).trans_eq
    rw [sub_eq_add_neg,← neg_mul,Real.exp_add,← mul_assoc]
  apply (weighted_shell Z Y hq ht L).trans
  have he : ‖Y‖ ≤ Real.exp (v*|t|)*‖X‖ := by
    rw [show ‖Y‖ = ‖X‖ from evolve_norm (energy_herm _ _) _ _]
    exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (by positivity))
  apply (add_le_add he le_rfl).trans_eq
  change _ = (1+4*Real.exp q * (2*(μ.dim:ℝ)^2*P.card)) * Real.exp (v*|t|) * ‖X‖
  unfold C
  ring

end Barrier.LightCone

