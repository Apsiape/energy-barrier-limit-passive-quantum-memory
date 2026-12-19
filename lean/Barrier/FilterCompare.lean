import Barrier.ShellInterpolation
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


variable {m : ℕ} {ν : Measure ℝ} {f : ℝ → Alg d} {g : ℝ → ℝ}
variable {k : ℝ → ℂ} {H : Alg d}



/-- Weighted comparison of two filtered evolutions. The agreement is
only required on terms meeting the physical j-neighborhood of P. -/
theorem filter_compare {h' : Interaction d} (hl : Physical μ L periodic loc h R)
    (hg : Physical μ L periodic loc h' R) (hp : P ⊆ R) (hne : P.Nonempty)
    (he : agree h h' μ.β (region periodic loc P j ∩ R))
    (hx : Supported d P X) (hq : 0 ≤ q) (hj : 0 ≤ j)
    (hk : Integrable k ν)
    (hm : ∀ v : ℝ, 0 ≤ v → Integrable (fun t : ℝ => ‖k t‖ * Real.exp (v * |t|)) ν) :
    let b := uniformBounds μ
    let C := listCost b P * moment ν k (speed b (2*q) μ.r+1)
    let D := frontCost b P (2*(q+1)) * moment ν k (speed b (2*(q+1)+1) μ.r)
    let Y := filtered ν k (μ.β • energy h) X - filtered ν k (μ.β • energy h') X
    let Z := balls periodic loc R P
    (∑ n ∈ Finset.range (L+1), shell Z Y n = Y) ∧
      shellCost Z Y q L ≤ 4 * Real.sqrt (C*D) * Real.exp (-q*j) * ‖X‖ := by
  intro b C D Y Z
  have ht := filter_difference hl hg hp he hx (show 0 ≤ 2*q by positivity) hj hk
    (hm _ (add_nonneg (speed_nonneg _ _ _) zero_le_one))
  have hn : ‖Y‖ ≤ C * ‖X‖ * Real.exp (-(2*q)*j) := by
    exact ht.trans_eq (by unfold C b; ring)
  have hr : 0 ≤ 2*(q+1) := by positivity
  have hh := filtered_localization hl hp hne hx hr hk (hm _ (speed_nonneg _ _ _))
  have hh' := filtered_localization hg hp hne hx hr hk (hm _ (speed_nonneg _ _ _))
  have hd : shellCost Z Y (2*(q+1)) L ≤ 2 * D * ‖X‖ := by
    apply (shell_sub_cost _ _ _ _ _).trans
    rw [two_mul D,add_mul]
    exact add_le_add hh.2.2 hh'.2.2
  constructor
  · unfold Y
    simp only [shell_sub,Finset.sum_sub_distrib]
    rw [hh.2.1,hh'.2.1]
  apply (shell_interpolate hn hd).trans_eq
  rw [show 2 * (C * ‖X‖) * (2 * D * ‖X‖) = (2*‖X‖)^2 * (C*D) by ring,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity)]
  ring

end Barrier.LightCone

