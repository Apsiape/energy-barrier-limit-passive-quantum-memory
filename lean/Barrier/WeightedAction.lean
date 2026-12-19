import Barrier.WeightedAtom
noncomputable section
open Matrix TwoD Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]


open SquareTrace
namespace Schatten
variable {p q : ℝ} {X Y : Op A}

open Example Thermal Thermal.Visible Complex.HadamardThreeLines
variable {K T ρ : Op A} {C s θ : ℝ} {Λ : Op A →L[ℂ] Op A}

variable [Nonempty A]

def action (Λ : Op A →L[ℂ] Op A) (K : Op A) (z : ℂ) (X : Op A) :=
  Λ (X * flow (-K) z) * flow K z

theorem action_near (hk : K.IsHermitian) (hl : ∀ X, ‖Λ X‖ ≤ C*‖X‖)
    (hc : 0 < C) {z : ℂ} (hz : z.re = 0) (hx : ‖X‖ ≤ 1) :
    ‖action Λ K z X‖ ≤ C := by
  apply (norm_mul_le _ _).trans
  apply (mul_le_of_le_one_right (norm_nonneg _) ((flow_strip hk).left _ hz)).trans
  exact (hl _).trans (mul_le_of_le_one_right hc.le
    (mul_contraction hx ((flow_strip hk.neg).left _ hz)))

theorem action_far (hk : K.IsHermitian)
    (hl : ∀ X, hs (Λ X * flow K (1/2)) ≤ C*hs (X * flow K (1/2)))
    (hc : 0 < C) {z : ℂ} (hz : z.re = 1/2) (hx : hs X ≤ 1) :
    hs (action Λ K z X) ≤ C := by
  let u := z-1/2
  have hu : u.re = 0 := by simp [u,hz]
  have h₁ : flow K z = flow K (1/2) * flow K u := by
    rw [← flow_add,show 1/2+u=z by unfold u; ring]
  have h₂ : flow (-K) z * flow K (1/2) = flow (-K) u := by
    rw [flow_neg,flow_neg,← flow_add,show -z+1/2 = -u by unfold u; ring]
  rw [action,h₁,← Matrix.mul_assoc]
  apply (hs_right _ _).trans
  apply (mul_le_of_le_one_right (hs_nn _) ((flow_strip hk).left _ hu)).trans
  apply (hl _).trans
  rw [Matrix.mul_assoc,h₂]
  exact mul_le_of_le_one_right hc.le ((hs_right _ _).trans
    ((mul_le_of_le_one_right (hs_nn _) ((flow_strip hk.neg).left _ hu)).trans hx))

theorem action_bound (hk : K.IsHermitian) (Λ : Op A →L[ℂ] Op A) :
    ∃ b : ℝ, ∀ z : ℂ, z.re ∈ Icc (0:ℝ) (1/2) → ∀ X : Op A, ‖X‖ ≤ 1 → ‖action Λ K z X‖ ≤ b := by
  obtain ⟨B,hB⟩ := (flow_strip hk).bound
  obtain ⟨D,hD⟩ := (flow_strip hk.neg).bound
  refine ⟨‖Λ‖*D*B,fun z hz X hx => ?_⟩
  have hh := (norm_mul_le X _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) hx).trans (hD z hz))
  have hl := (Λ.le_opNorm _).trans (mul_le_mul_of_nonneg_left hh (norm_nonneg _))
  exact (norm_mul_le _ _).trans (mul_le_mul hl (hB z hz) (norm_nonneg _)
    ((norm_nonneg _).trans hl))

end Schatten
end Barrier


