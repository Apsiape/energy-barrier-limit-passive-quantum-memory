import Barrier.KimOrdered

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


open Schatten

theorem gibbs_log [Nonempty A] {K : Op A} (h : K.IsHermitian) :
    QIT.mlog (gibbs 1 K) = Real.log (Schatten.weight (-K))⁻¹ • (1 : Op A) + -K := by
  rw [← thermal_gibbs,thermal]
  change CFC.log _ = _
  rw [CFC.log_smul' _ (inv_pos.mpr (weight_pos h.neg)) (exp_strict h.neg),
    CFC.log_exp _ h.neg.isSelfAdjoint,Algebra.algebraMap_eq_smul_one]

theorem split_log [Nonempty (A × S × B)] {K : Op (A × S × B)} (h : K.IsHermitian)
    (hs : Split K) : Split (QIT.mlog (gibbs 1 K)) := by
  obtain ⟨L,R,he⟩ := hs
  refine ⟨Real.log (Schatten.weight (-K))⁻¹ • (1 : Op (A × S)) - L,-R,?_⟩
  rw [gibbs_log h,map_sub,map_neg,← Complex.coe_smul _ (1 : Op (A × S)),map_smul,map_one,Complex.coe_smul,he]
  abel

theorem ordered_evolution [Nonempty A] [Nonempty S] [Nonempty B] {K : Op (A × S × B)}
    (h : K.IsHermitian) (hs : Split K) {c : ℝ} (hc : 0 ≤ c)
    (ho : ∀ t : ℝ, Ordered (flow (-K) (t*Complex.I)) (Real.exp (c*(Real.cosh t-1)))) :
    cmi (gibbs 1 K) ≤ 2*c := by
  obtain ⟨hg,hp⟩ := gibbs_faithful h
  apply ordered_cmi hg hp.posDef (split_log h hs) hc
  intro z hz
  let r := Real.log (Schatten.weight (-K))⁻¹
  have hh : (r • (1 : Op (A × S))).IsHermitian :=
    isHermitian_one.smul (by simp [IsSelfAdjoint])
  have hv : ‖flow (r • (1 : Op (A × S))) z‖ ≤ 1 :=
    (CStarRing.norm_of_mem_unitary (flow_unitary hh hz)).le
  have he : onAS B (r • (1 : Op (A × S))) = r • (1 : Op (A × S × B)) := by
    rw [← Complex.coe_smul,map_smul,map_one,Complex.coe_smul]
  have ht := (ho z.im).left hv
  rw [← flow_map,he,show (z.im:ℂ)*Complex.I = z by
    apply Complex.ext <;> simp [hz]] at ht
  rw [mpow,gibbs_log h,flow_split ((Commute.one_left _).smul_left _)]
  exact ht

end Kim
end Barrier

