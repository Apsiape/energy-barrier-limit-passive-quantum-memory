import Barrier.BallRegion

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

open Complex.HadamardThreeLines
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

open scoped ComplexConjugate
open TwoD.B
variable {d : Sites S} {P U : Finset S} {s : ℝ}


def evolutionCost (v r : ℝ) :=
  64 + (16*((1+6*r)*Real.exp v)+12)*(16*(32+v)*Real.exp 2)

theorem evolution_cost {μ : Micro} {v r C M w e : ℝ} (hw : 0 ≤ w)
    (hv : 0 ≤ v) (hr : 0 ≤ r) (hc : C ≤ (1+6*r)*Real.exp v)
    (hm : M ≤ v) {j : ℕ} (hj : (1/2:ℝ)^j ≤ 4 * Real.exp (-decayRate μ * w))
    (he : e ≤ 2)
    (ht : ∀ δ : ℝ, 0 < δ → δ ≤ 1/4 →
      16*(8*(1/2:ℝ)^j + M*Real.exp (-w))*Real.exp 2 ≤ δ^4 →
      e ≤ 2*(8*(1/2:ℝ)^j)+(16*C+12)*δ) :
    e ≤ evolutionCost v r * Real.exp (-decayRate μ * w / 4) := by
  let a := 16*(32+v)*Real.exp 2
  let t := Real.exp (-decayRate μ * w / 4)
  have ha : 1 ≤ a := by
    unfold a
    nlinarith [Real.one_le_exp_iff.mpr (by norm_num : (0:ℝ) ≤ 2)]
  have ha' : 0 < a := by linarith
  have ht' : 0 < t := Real.exp_pos _
  have he' : Real.exp (-w) ≤ Real.exp (-decayRate μ * w) := by
    rw [Real.exp_le_exp,neg_mul,neg_le_neg_iff]
    exact mul_le_of_le_one_left hw (decay_le_one _)
  have hl : Real.exp (-decayRate μ * w) ≤ t := Real.exp_le_exp.mpr
    (by nlinarith [mul_nonneg (decayRate_pos μ).le hw])
  have hs : 16*(8*(1/2:ℝ)^j + M*Real.exp (-w))*Real.exp 2 ≤ (a*t)^4 := by
    have hu : M*Real.exp (-w) ≤ v*Real.exp (-decayRate μ * w) :=
      mul_le_mul hm he' (Real.exp_pos _).le hv
    have hf : t^4 = Real.exp (-decayRate μ * w) := by
      unfold t
      rw [← Real.exp_nat_mul]; push_cast; congr 1; ring
    rw [mul_pow,hf]
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_self_pow₀ ha (by decide : (4:ℕ) ≠ 0))
      (Real.exp_pos _).le)
    unfold a
    rw [mul_right_comm (16*(32+v))]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    linarith
  have hu : e ≤ 64*t + (16*((1+6*r)*Real.exp v)+12)*(a*t) := by
    rcases le_total (a*t) (1/4) with hh|hh
    · exact (ht _ (by positivity) hh hs).trans
        (add_le_add (by linarith) (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))
    apply he.trans
    have hx : 0 ≤ 16*((1+6*r)*Real.exp v) := by positivity
    linarith [mul_nonneg hx (show 0 ≤ a*t by positivity)]
  exact hu.trans_eq (by unfold evolutionCost; change _ = (64 + _ * a) * t; ring)

theorem fullPath_two [Nonempty A] (B : Op A) {K X : Op A} (hK : K.IsHermitian)
    (hx : X ∈ unitary (Op A)) (s : ℝ) {z : ℂ} (hz : z.re = 0) :
    ‖fullPath B K s X z-X‖ ≤ 2 := by
  have hn := CStarRing.norm_of_mem_unitary hx
  apply (norm_sub_le _ _).trans
  apply (add_le_add ((cKick_le (log_herm B) hz _).trans
    (cKick_le hK (show (2*z*s).re = 0 by simp [Complex.mul_re,hz]) X)) le_rfl).trans
  rw [hn]; norm_num

end Schatten
end Barrier

