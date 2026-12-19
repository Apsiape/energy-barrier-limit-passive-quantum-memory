import Barrier.Sampling
import Barrier.Dilution

noncomputable section
open Matrix TwoD Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]

open Filter Topology SquareTrace
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

variable {C D E F : Type} [Fintype C] [Fintype D] [Fintype E] [Fintype F]
  [DecidableEq C] [DecidableEq D] [DecidableEq E] [DecidableEq F]


/-- Absorb the logarithm in the optimized cost, including the endpoint zero. -/
theorem costRate_ninth {x : ℝ} (hx : 0 ≤ x) (h1 : x ≤ 1) :
    costRate x ≤ 73 * x ^ (1/9 : ℝ) := by
  rcases hx.eq_or_lt with rfl | hp
  · simp [costRate]
  have ht := Real.rpow_pos_of_pos hp (1/72 : ℝ)
  have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr ht)
  rw [Real.log_inv,Real.log_rpow hp] at hl
  have hz := mul_le_mul_of_nonneg_left hl ht.le
  rw [mul_sub,mul_inv_cancel₀ ht.ne'] at hz
  have h : x ^ (1/72 : ℝ) * (1 + |Real.log x|) ≤ 73 := by
    rw [abs_of_nonpos (Real.log_nonpos hp.le h1)]
    linarith
  rw [costRate, show (1/8:ℝ) = 1/9+1/72 by norm_num, Real.rpow_add hp,
    mul_assoc, mul_comm 73]
  exact mul_le_mul_of_nonneg_left h (by positivity)

theorem logDim_nonneg (A : Type) [Fintype A] [Nonempty A] :
    0 ≤ Real.log (Fintype.card A) :=
  Real.log_nonneg (by exact_mod_cast (Fintype.card_pos (α := A)))

theorem logDim_prod (A B : Type) [Fintype A] [Fintype B] [Nonempty A] [Nonempty B] :
    Real.log (Fintype.card (A × B)) =
      Real.log (Fintype.card A) + Real.log (Fintype.card B) := by
  rw [Fintype.card_prod,Nat.cast_mul,Real.log_mul (by positivity) (by positivity)]

/-- A dimension bound involving just the left and middle systems. -/
theorem cost_ninth :
    ∃ K : ℝ, 0 < K ∧ ∀ (A S B : Type) [Fintype A] [Fintype S] [Fintype B]
      [DecidableEq A] [DecidableEq S] [DecidableEq B] (ρ : Op (A × S × B)), State ρ →
      EC (ends ρ) ≤ K * (1 + Real.log (Fintype.card A) + Real.log (Fintype.card S)) *
        cmi ρ ^ (1/9 : ℝ) := by
  obtain ⟨_,C,_,hc,h⟩ := TheoremD
  refine ⟨max (73*C) 1,by positivity,?_⟩
  intro A S B _ _ _ _ _ _ ρ hρ
  have := hρ.left.inhabited
  have := hρ.right.left.inhabited
  have ha := logDim_nonneg A
  have hs := logDim_nonneg S
  have hz := hρ.cmi_nonneg
  have hd := hρ.smaller_ge_one
  have hm := Real.log_le_log (by linarith : 0 < smaller A B)
    (show smaller A B ≤ Fintype.card A by unfold smaller; exact_mod_cast min_le_left _ _)
  rcases le_total (cmi ρ) 1 with hx | hx
  · apply (h A S B ρ hρ).2.trans
    have hl := Real.log_nonneg hd
    have he := hρ.right.left.entropy_nonneg
    apply le_trans (mul_le_mul_of_nonneg_left (costRate_ninth hz hx) (by positivity))
    rw [← mul_assoc, mul_right_comm _ _ (73:ℝ),mul_comm C]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (le_max_left _ _) (by linarith [hρ.right.left.entropy_dim])
        (by positivity) (by positivity)) (by positivity)
  · apply hρ.outer.cost_dim.trans
    apply le_trans (b := 1 + Real.log (Fintype.card A) + Real.log (Fintype.card S)) (by linarith)
    apply le_trans (le_mul_of_one_le_left (by positivity) (le_max_right (73*C) 1))
    exact le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hx (by norm_num))

end Barrier

