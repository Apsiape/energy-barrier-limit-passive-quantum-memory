import Barrier.BestCost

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


namespace RingRecord

variable {X P R W T Z : Type} [Fintype X] [Fintype P] [Fintype R] [Fintype W] [Fintype T]
  [Fintype Z] [DecidableEq X] [DecidableEq P] [DecidableEq R] [DecidableEq W]
  [DecidableEq T] [DecidableEq Z]


open DoubleCut MeasureTheory


variable {ρ : Op (Live (X × P) R S W T F)}

def total (ρ : Op (Live A R S W T F)) (t : ℝ) :=
  delta ρ t + (delta (joinLeft ρ) t + delta (joinLeft (joinLeft ρ)) t)

def bar (ρ : Op (Live A R S W T F)) := ∫ t, total ρ t ∂edgeLaw

theorem total_cont {ρ : Op (Live A R S W T F)} (h : State ρ) :
    Continuous (total ρ) :=
  (delta_cont h).add ((delta_cont h.joinLeft).add (delta_cont h.joinLeft.joinLeft))

theorem total_nonneg {ρ : Op (Live A R S W T F)} (h : State ρ) (t : ℝ) : 0 ≤ total ρ t :=
  add_nonneg (delta_state h t).cmi_nonneg
    (add_nonneg (delta_state h.joinLeft t).cmi_nonneg (delta_state h.joinLeft.joinLeft t).cmi_nonneg)

theorem bar_nonneg {ρ : Op (Live A R S W T F)} (h : State ρ) : 0 ≤ bar ρ :=
  integral_nonneg (total_nonneg h)

theorem best_trivial (h : State ρ) (t : ℝ) :
    best ρ t ≤ 4 * Real.log (Fintype.card X) := by
  let Q := trivialPOVM S
  obtain ⟨ha,hb,hc⟩ := states Q (vector_pure h t).1
  have hz := hc.cmi_upper
  rw [Fintype.card_fin,show (Q.count:ℝ) = 1 by change ((1:ℕ):ℝ) = 1; norm_num,Real.log_one] at hz
  apply (best_le h Q t).trans
  change cmi (live (vector ρ t)) + cmi (remaining Q (vector ρ t)) +
    cmi (extra Q (vector ρ t)) ≤ _
  linarith [ha.cmi_upper,hb.cmi_upper]

theorem small_bar (h : State ρ) (hu : bar ρ ≤ 1)
    {K : ℝ} (hk : 0 < K)
    (hb : ∀ t, best ρ t ≤ delta (joinLeft ρ) t + delta (joinLeft (joinLeft ρ)) t +
        K * recordSize (X × P) R S *
        (delta ρ t ^ (1/9:ℝ) + delta (joinLeft ρ) t ^ (1/8:ℝ))) :
    (∫ t, best ρ t ∂edgeLaw) ≤ (1+2*K) * recordSize (X × P) R S * bar ρ ^ (1/9:ℝ) := by
  have hn := (size_bounds h).1
  have hz := bar_nonneg h
  have hm : 0 ≤ K * recordSize (X × P) R S := mul_nonneg hk.le (by linarith)
  have hp (t) : best ρ t ≤ total ρ t + K * recordSize (X × P) R S *
      (total ρ t ^ (1/9:ℝ) + total ρ t ^ (1/8:ℝ)) := by
    have h₁ : 0 ≤ delta ρ t := (delta_state h t).cmi_nonneg
    have h₂ : 0 ≤ delta (joinLeft ρ) t := (delta_state h.joinLeft t).cmi_nonneg
    have h₃ : 0 ≤ delta (joinLeft (joinLeft ρ)) t := (delta_state h.joinLeft.joinLeft t).cmi_nonneg
    unfold total
    exact (hb t).trans (add_le_add (by linarith) (mul_le_mul_of_nonneg_left
      (add_le_add (Real.rpow_le_rpow h₁ (by linarith) (by norm_num))
        (Real.rpow_le_rpow h₂ (by linarith) (by norm_num))) hm))
  have hc := total_cont h
  have h₁ := edgeLaw_integrable (hc.rpow_const (fun _ => Or.inr (by norm_num : (0:ℝ) ≤ 1/9)))
  have h₂ := edgeLaw_integrable (hc.rpow_const (fun _ => Or.inr (by norm_num : (0:ℝ) ≤ 1/8)))
  have h₃ := (h₁.add h₂).const_mul (K * recordSize (X × P) R S)
  have hi := integral_mono (best_integrable h) ((edgeLaw_integrable hc).add h₃) hp
  simp only [Pi.add_apply] at h₃ hi
  rw [integral_add (edgeLaw_integrable hc) h₃,integral_const_mul,integral_add h₁ h₂] at hi
  have hy : bar ρ ^ (1/8:ℝ) ≤ bar ρ ^ (1/9:ℝ) := by
    rcases hz.eq_or_lt with hz|hz
    · simp [← hz]
    exact Real.rpow_le_rpow_of_exponent_ge hz hu (by norm_num)
  have hs : bar ρ ≤ bar ρ ^ (1/9:ℝ) := Real.self_le_rpow_of_le_one hz hu (by norm_num)
  apply hi.trans
  apply le_trans (add_le_add hs (mul_le_mul_of_nonneg_left (add_le_add
    (edge_rpow hc (total_nonneg h) (by norm_num : (0:ℝ) ≤ 1/9) (by norm_num))
    ((edge_rpow hc (total_nonneg h) (by norm_num : (0:ℝ) ≤ 1/8) (by norm_num)).trans hy)) hm))
  change bar ρ ^ (1/9:ℝ) + _ * (bar ρ ^ (1/9:ℝ) + bar ρ ^ (1/9:ℝ)) ≤ _
  linarith [mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ bar ρ ^ (1/9:ℝ))]

end RingRecord
end Barrier

