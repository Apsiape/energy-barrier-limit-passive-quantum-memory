import Barrier.CutCost
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
open TwoD TwoD.B
namespace Barrier.Thermal
open LightCone
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

open Propagation
variable {h : Interaction d} {P U R : Finset S}
variable {b : Bounds} {r a t q j : ℝ}
variable {μ : Micro} {L : ℕ} {periodic : Bool} {loc : S → Point μ L}


open Schatten
variable {Z : ℕ → Finset S} {X : Alg d}


variable {m : ℕ} {ν : Measure ℝ} {f : ℝ → Alg d} {g : ℝ → ℝ}
variable {k : ℝ → ℂ} {H : Alg d}

variable {y v : ℝ} {h' : Interaction d}


theorem cut_expansion (hl : Physical μ L periodic loc h R) (hp : P ⊆ R)
    (hne : P.Nonempty) (hx : Supported d P X) (hy : |y| ≤ 1/2) :
    let Z := balls periodic loc R P
    let Y := cutIntegral y (μ.β • energy h) X
    (∀ n, Supported d (Z n) (shell Z Y n)) ∧
      (∑ n ∈ Finset.range (L+1), shell Z Y n = Y) ∧
      ∀ q, 0 ≤ q → shellCost Z Y q L ≤ localPrice μ P q y * ‖X‖ := by
  intro Z Y
  refine ⟨shell_supported (balls_mono _ _ _ _) Y,shell_exact ?_,
    fun _ hq => cut_cost hl hp hne hx hq hy⟩
  unfold Z
  rw [balls_last periodic loc R hne]
  exact cut_support hl hp hx hy

def diffPrice (μ : Micro) (P : Finset S) (q y : ℝ) :=
  4 * Real.sqrt (comparePrice μ P (2*q) y * localPrice μ P (2*(q+1)) y)

theorem cut_difference (hl : Physical μ L periodic loc h R) (hg : Physical μ L periodic loc h' R)
    (hp : P ⊆ R) (hne : P.Nonempty) (he : agree h h' μ.β (region periodic loc P j ∩ R))
    (hx : Supported d P X) (hq : 0 ≤ q) (hj : 0 ≤ j) (hy : |y| ≤ 1/2) :
    let Z := balls periodic loc R P
    let Y := cutIntegral y (μ.β • energy h) X - cutIntegral y (μ.β • energy h') X
    (∀ n, Supported d (Z n) (shell Z Y n)) ∧
      (∑ n ∈ Finset.range (L+1), shell Z Y n = Y) ∧
      shellCost Z Y q L ≤ diffPrice μ P q y * Real.exp (-q*j) * ‖X‖ := by
  intro Z Y
  have hn := cut_compare hl hg hp he hx (show 0 ≤ 2*q by positivity) hj hy
  let C := comparePrice μ P (2*q) y
  let D := localPrice μ P (2*(q+1)) y
  have hr : 0 ≤ 2*(q+1) := by positivity
  have hd : shellCost Z Y (2*(q+1)) L ≤ 2 * D * ‖X‖ := by
    apply (shell_sub_cost _ _ _ _ _).trans
    rw [two_mul D,add_mul]
    exact add_le_add (cut_cost hl hp hne hx hr hy) (cut_cost hg hp hne hx hr hy)
  refine ⟨shell_supported (balls_mono _ _ _ _) Y,shell_exact ?_,?_⟩
  · unfold Z
    rw [balls_last periodic loc R hne]
    exact supported_sub (cut_support hl hp hx hy) (cut_support hg hp hx hy)
  apply (shell_interpolate hn hd).trans_eq
  change 2*Real.sqrt (2*(C*‖X‖)*(2*D*‖X‖))*Real.exp (-q*j) =
    4*Real.sqrt (C*D)*Real.exp (-q*j)*‖X‖
  rw [show 2 * (C * ‖X‖) * (2 * D * ‖X‖) = (2*‖X‖)^2 * (C*D) by ring,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity)]
  ring

end Barrier.Thermal

