import Barrier.SpatialPotential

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

open NormedSpace


open TwoD.B
variable {d : Sites S} {P U : Finset S}

variable {μ : Micro} {L : ℕ} {periodic : Bool} {loc : S → Point μ L}
variable {h : Interaction d} {Q I : Finset S} {w s v : ℝ}


/-- A common sufficient lower bound on m, with p = 2m. -/
def patchThreshold (μ : Micro) (w : ℝ) :=
  2 + 4*(2*w+1)*adCost (uniformBounds μ) + 2*ballScale μ w

theorem patch_conditions (μ : Micro) (hw : 1 ≤ w) {m : ℝ}
    (hm : patchThreshold μ w ≤ m) :
    let b := uniformBounds μ
    let s := 1/(2*m)
    1 < m ∧ |s| ≤ s₀ b ∧ |s| ≤ 1 ∧ s*adCost b*8 ≤ 1/2 ∧
      (2*w+1)*|s| *adCost b*4 ≤ 1/2 ∧ 4*ballScale μ w*|s| ≤ 1 := by
  intro b s
  have hp := adCost_pos b
  have hj := zero_le_one.trans (uniformBounds μ).hJ
  have hb : 0 ≤ ballScale μ w := by unfold ballScale; positivity
  change 2 + 4*(2*w+1)*adCost b + 2*ballScale μ w ≤ m at hm
  have h0 : 1 < m := by nlinarith
  have h2 : 0 < 2*m := by linarith
  have h8 : 8*adCost b ≤ m := by nlinarith
  unfold s
  rw [abs_of_pos (one_div_pos.mpr h2)]
  refine ⟨h0,?_,?_,?_,?_,?_⟩
  · rw [one_div,show s₀ b = (2*adCost b)⁻¹ by unfold s₀ adCost; ring]
    exact (inv_le_inv₀ h2 (by positivity)).mpr (by linarith)
  · rw [div_le_iff₀ h2]
    linarith
  · rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ h2]
    linarith
  · rw [← mul_div_assoc,div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ h2]
    linarith
  · rw [← mul_div_assoc,div_le_iff₀ h2]
    nlinarith

end Schatten
end Barrier

