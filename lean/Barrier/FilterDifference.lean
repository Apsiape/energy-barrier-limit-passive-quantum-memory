import Barrier.ChangeList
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



theorem filter_difference {h' : Interaction d} (hl : Physical μ L periodic loc h R)
    (hg : Physical μ L periodic loc h' R) (hp : P ⊆ R)
    (he : agree h h' μ.β (region periodic loc P j ∩ R))
    (hx : Supported d P X) (hq : 0 ≤ q) (hj : 0 ≤ j)
    (hk : Integrable k ν) (hm : Integrable (fun t : ℝ => ‖k t‖ *
      Real.exp ((speed (uniformBounds μ) q μ.r+1) * |t|)) ν) :
    let b := uniformBounds μ
    ‖filtered ν k (μ.β • energy h) X - filtered ν k (μ.β • energy h') X‖ ≤
      listCost b P * ‖X‖ * moment ν k (speed b q μ.r+1) * Real.exp (-q*j) := by
  intro b
  let v := speed b q μ.r+1
  let D := listCost b P * ‖X‖
  let f (t : ℝ) := D * (‖k t‖ * Real.exp (v*|t|)) * Real.exp (-q*j)
  have hf : Integrable f ν := (hm.const_mul D).mul_const _
  have hi := integrable_evolve (energy_herm h μ.β) hk X
  have hi' := integrable_evolve (energy_herm h' μ.β) hk X
  unfold filtered
  rw [← integral_sub hi hi']
  apply (norm_integral_le_integral_norm _).trans
  apply le_trans (b := ∫ t, f t ∂ν)
  · refine integral_mono (hi.sub hi').norm hf fun t => ?_
    dsimp only
    rw [← smul_sub,norm_smul]
    apply (mul_le_mul_of_nonneg_left (physical_compare hl hg hp he hx hq hj t)
      (norm_nonneg _)).trans_eq
    change ‖k t‖ * (D * Real.exp (v*|t|-q*j)) = f t
    unfold f
    rw [sub_eq_add_neg,← neg_mul,Real.exp_add]
    ring
  unfold f
  rw [integral_mul_const,integral_const_mul]
  exact le_rfl

end Barrier.LightCone

