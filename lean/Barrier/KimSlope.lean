import Barrier.KimMarginal

noncomputable section
open Matrix TwoD Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]

open scoped ComplexConjugate
open SquareTrace
namespace Kim
variable {ρ : Op (A × S × B)}


def test (ρ : Op (A × S × B)) (z : ℂ) :=
  trace (combined ρ (1-z) * mpow ρ z)

def Split (M : Op (A × S × B)) :=
  ∃ L : Op (A × S), ∃ R : Op (S × B), M = onAS B L + onSB A R

theorem tr_split (h : State ρ) (hp : ρ.PosDef) {M : Op (A × S × B)} (hm : Split M) :
    trace (combined ρ 1 * M) = trace (ρ * M) := by
  obtain ⟨L,R,rfl⟩ := hm
  rw [Matrix.mul_add,Matrix.mul_add,trace_add,trace_add,
    left_marginal h hp,right_marginal h hp]

theorem test_zero (h : State ρ) (hp : ρ.PosDef) : test ρ 0 = 1 := by
  simpa [test,mpow,h.2] using left_marginal h hp 1

theorem test_slope (h : State ρ) (hp : ρ.PosDef) (hm : Split (QIT.mlog ρ)) :
    HasDerivAt (test ρ) (cmi ρ : ℂ) 0 := by
  have := h.inhabited
  let X := logSB ρ
  let Y := minusLogS ρ
  let Z := logAS ρ
  let T := flow X 1 * flow Y 1 * Y * flow Z 1
  let P := combined ρ 1
  have hd : HasDerivAt (combined ρ) (X*P + T + P*Z) 1 := by
    convert! ((hasDerivAt_exp_smul_const' X (1:ℂ)).mul
      (hasDerivAt_exp_smul_const Y (1:ℂ))).mul (hasDerivAt_exp_smul_const Z (1:ℂ)) using 1
    simp only [T,P,combined,X,Y,Z,flow,Pi.mul_apply,Matrix.add_mul,Matrix.mul_assoc]
  have hg : HasDerivAt (fun z => combined ρ (1-z)) (-(X*P+T+P*Z)) 0 := by
    have hh := (hasDerivAt_id' (0:ℂ)).const_sub 1
    have hd' : HasDerivAt (combined ρ) (X*P+T+P*Z) (1-0) := by simpa using hd
    simpa only [Function.comp_def,neg_smul,one_smul] using! hd'.scomp 0 hh
  have hr : HasDerivAt (mpow ρ) (QIT.mlog ρ) 0 :=
    (flow_strip (log_herm ρ)).slope
  have ht : trace T = trace (ρ * Y) := by
    have he := middle_insertion h hp (QIT.mlog (dropR (dropL ρ)))
    unfold T X Y Z
    unfold minusLogS at he ⊢
    rw [Matrix.mul_neg,Matrix.neg_mul,trace_neg,he,Matrix.mul_neg,trace_neg]
  convert! (trCLM _).hasFDerivAt.comp_hasDerivAt 0 (hg.mul hr) using 1
  change (cmi ρ:ℂ) = trace (-(X*P+T+P*Z)*mpow ρ 0 + combined ρ (1-0)*QIT.mlog ρ)
  rw [show mpow ρ 0 = 1 from flow_zero _,Matrix.mul_one,sub_zero,trace_add,trace_neg,
    trace_add,trace_add,trace_mul_comm X,ht,tr_split h hp hm]
  change (cmi ρ:ℂ) = -(trace (combined ρ 1 * logSB ρ) + trace (ρ * minusLogS ρ) +
    trace (combined ρ 1 * logAS ρ)) + trace (ρ * QIT.mlog ρ)
  rw [logSB,logAS,right_marginal h hp,left_marginal h hp]
  have he := order_slope h
  simp only [Matrix.mul_add,Matrix.mul_neg,trace_add,trace_neg,logSB,logAS] at he
  linear_combination he

end Kim
end Barrier

