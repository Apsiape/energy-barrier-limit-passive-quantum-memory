import Barrier.Readout

noncomputable section
open Matrix TwoD
open scoped Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B E : Type} [Fintype A] [Fintype B] [Fintype E]
    [DecidableEq A] [DecidableEq B] [DecidableEq E]

theorem scaled_score {φ : Op (A × B)} (h : State φ) (p : ℝ) :
    H (dropR (p • φ)) - Real.negMulLog (trace (p • φ)).re = p * H (dropR φ) := by
  rw [show dropR (p • φ) = p • dropR φ from QIT.ptrR_rsmul _ _,
    H_scale h.left.1.isHermitian, h.left.2,trace_smul,h.2,Complex.real_smul,
    mul_one,Complex.ofReal_re,Complex.one_re,one_mul,add_sub_cancel_right]

theorem EF_le_readCost {ψ : Op ((A × B) × E)} (h : State ψ) (P : POVM E) :
    EF (dropR ψ) ≤ readCost P ψ := by
  let F (i : Fin P.count) := steer ψ (P.effect i)
  let p (i) := (trace (F i)).re
  have hs : ∑ i, F i = dropR ψ := steer_sum ψ P
  have hn (i) : 0 ≤ p i := (Complex.nonneg_iff.mp (steer_psd h P i).trace_nonneg).1
  have ht : ∑ i, p i = 1 := by
    unfold p
    rw [← Complex.re_sum,← trace_sum,hs,h.left.2,Complex.one_re]
  let q : Prior P.count := ⟨p,hn,ht⟩
  choose φ hφ he using fun i => normalize_or (steer_psd h P i) h.left (show (trace (F i)).re = p i from rfl)
  have hm : ∑ i, q.p i • φ i = dropR ψ :=
    (Finset.sum_congr rfl (fun i _ => he i)).trans hs
  have hh := EF_convex q φ hφ
  rw [hm] at hh
  rw [readCost_sum h P]
  apply hh.trans
  apply Finset.sum_le_sum
  intro i _
  rw [← he i,scaled_score (hφ i)]
  exact mul_le_mul_of_nonneg_left (hφ i).EF_le_entropy (hn i)

theorem optimal_readCost {ψ : Op ((A × B) × E)} (h : Pure ψ) :
    ∃ P : POVM E, readCost P ψ = EF (dropR ψ) := by
  obtain ⟨n,p,φ,P,e,_,hφ,_,he,hi,hj⟩ := State.formation_readout h
  refine ⟨P,?_⟩
  rw [readCost_sum h.1, he, ← Equiv.sum_comp e.symm, Fintype.sum_sum_type]
  have hz : dropR (0 : Op (A × B)) = 0 := by ext; simp [dropR]
  have ht : H (0 : Op A) = 0 := by
    simpa using H_scale h.1.left.left.1.isHermitian 0
  simp only [hi,hj,scaled_score (hφ _).1,hz,ht,trace_zero,Complex.zero_re,Real.negMulLog_zero,
    sub_zero,Finset.sum_const_zero,add_zero]

end Barrier
