import Barrier.Localization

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
open scoped ComplexConjugate
open Thermal
variable [Nonempty A] {H K W T D E σ : Op A} {s C ε : ℝ}


/-- Interpolate a two-sided exponential between vertical edges. -/
theorem two_weights (hh : H.IsHermitian) (hk : K.IsHermitian)
    (hw : ‖W‖ ≤ C) (hc : 0 < C)
    (he : ‖flow H (1/2) * W * flow K (1/2)‖ ≤ C)
    (hs : s ∈ Icc (0:ℝ) (1/2)) : ‖flow H s * W * flow K s‖ ≤ C := by
  let f := fun z => flow H z * W * flow K z
  have hf : Differentiable ℂ f :=
    ((flow_strip hh).holo.mul_const _).mul (flow_strip hk).holo
  have hb : BddAbove ((norm ∘ f) '' verticalClosedStrip 0 (1/2)) := by
    obtain ⟨a,ha⟩ := (flow_strip hh).bound
    obtain ⟨b,hb⟩ := (flow_strip hk).bound
    refine ⟨a*C*b,?_⟩
    rintro _ ⟨z,hz,rfl⟩
    exact quad_bound _ _ _ (ha z hz) hw (hb z hz)
  apply strip_max hf.diffContOnCl hb hc _ (z := (s:ℂ)) hs
  intro z hz
  rcases hz with hz|hz
  · exact (quad_bound _ _ _ ((flow_strip hh).left z hz) hw
      ((flow_strip hk).left z hz)).trans_eq (by ring)
  let u := z - 1/2
  have hu : u.re = 0 := by simp [u,hz]
  have heq : f z = flow H u * (flow H (1/2) * W * flow K (1/2)) * flow K u := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← flow_add,Matrix.mul_assoc _ (flow K (1/2)),
      ← flow_add,show u+1/2=z by unfold u; ring,show 1/2+u=z by unfold u; ring]
  rw [heq]
  exact (quad_bound _ _ _ ((flow_strip hh).left u hu) he
    ((flow_strip hk).left u hu)).trans_eq (by ring)

theorem half_real (H : Op A) : flow H (1/2) = boltz (-(1/2)) H := by
  simpa using flow_real H (1/2)

theorem pp_flow (ht : T.PosDef) (s : ℝ) : positivePower T s = flow (QIT.mlog T) s := by
  have he := pp_exp (log_herm T) s
  have hT : NormedSpace.exp (QIT.mlog T) = T := CFC.exp_log T ht.isStrictlyPositive
  rw [hT] at he
  rw [he,flow,Complex.coe_smul]

theorem flow_undo (H : Op A) (z : ℂ) : flow (-H) z * flow H z = 1 := by
  rw [flow_neg,← flow_add,neg_add_cancel,flow_zero]

theorem flow_redo (H : Op A) (z : ℂ) : flow H z * flow (-H) z = 1 :=
  mul_eq_one_comm.mp (flow_undo _ _)

theorem real_flow_adj (hh : H.IsHermitian) (r : ℝ) :
    (flow H r)ᴴ = flow H r := by rw [flow_adj hh,Complex.conj_ofReal]

theorem half_factor (ht : T.PosDef) :
    flow (QIT.mlog T) (1/2) * (flow (QIT.mlog T) (1/2))ᴴ = T := by
  rw [flow_adj (log_herm T),show conj (1/2:ℂ) = 1/2 by rw [map_div₀,map_one,map_ofNat],
    ← flow_add,show (1/2:ℂ)+1/2=1 by norm_num]
  exact mpow_one ht

theorem gram_strict (hx : IsUnit X) : (X * Xᴴ).PosDef := by
  have hu : IsUnit (X * Xᴴ) := hx.mul hx.star
  exact (hu.isStrictlyPositive (Matrix.nonneg_iff_posSemidef.mpr
    (Matrix.posSemidef_self_mul_conjTranspose _))).posDef

end Schatten
end Barrier

