import Barrier.FrozenAmplify
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder ComplexConjugate
open TwoD TwoD.B
namespace Barrier.Production
open Schatten
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]
  {K H U : Op S} {β t u v T : ℝ} {P : Propagator S} {L : ℝ → SuperC S}

variable {M : SuperC S} {ρ V X W : Op (A × S)}

theorem semigroup_deriv (M : SuperC S) (X : Op (A × S)) :
    HasDerivAt (fun t : ℝ => extend (NormedSpace.exp (t • M) : SuperC S) X)
      (amplify A M X) 0 := by
  refine eval_deriv (atInput X) (g := fun s => NormedSpace.exp (s • M)) (D := M) ?_
  simpa [NormedSpace.exp_zero] using! hasDerivAt_exp_smul_const M (0:ℝ)

theorem kills_one (A : Type) [Fintype A] [DecidableEq A] (hm : Frozen M) :
    amplify A M 1 = 0 := by
  let f (t : ℝ) := extend (NormedSpace.exp (t • M) : SuperC S) (1:Op (A × S))
  have he (t : ℝ) (ht : 0 ≤ t) : f t = 1 := by
    obtain ⟨F,hf⟩ := hm t ht
    obtain ⟨D,hd,hk⟩ := joint_kraus A F hf
    unfold f
    rw [hk]
    simpa only [Matrix.mul_one] using hd
  have hh : HasDerivWithinAt f 0 (Ici 0) 0 :=
    (hasDerivWithinAt_const _ _ _).congr (fun t ht => he t ht) (he _ le_rfl)
  have hu := uniqueDiffOn_Ici (0:ℝ) 0 (mem_Ici.mpr le_rfl)
  exact ((semigroup_deriv M (1:Op (A × S))).hasDerivWithinAt.derivWithin hu).symm.trans
    (hh.derivWithin hu)

theorem generator_test (hm : Frozen M) (hρ : State ρ)
    (hv : V ∈ unitary _) (hx : X ∈ unitary _) (hw : W ∈ unitary _)
    (he : V * X * W = 1) :
    (trace (ρ * (V * amplify A M X * W))).re ≤ 0 := by
  let ev := (Complex.reCLM.comp ((trCLM (A × S)).restrictScalars ℝ))
  let f (t : ℝ) := extend (NormedSpace.exp (t • M) : SuperC S) X
  have hd : HasDerivAt (fun t : ℝ => (trace (ρ * (V * f t * W))).re)
      (trace (ρ * (V * amplify A M X * W))).re 0 :=
    ev.hasFDerivAt.comp_hasDerivAt _
      ((((semigroup_deriv M X).const_mul V).mul_const W).const_mul ρ)
  apply Strip.slope_nonpos hd
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  obtain ⟨F,hf⟩ := hm t ht.le
  obtain ⟨D,hu,hk⟩ := joint_kraus A F hf
  have h0 : f 0 = X := by unfold f; rw [show (0:ℝ) • M = (0:SuperC S) from zero_smul ℝ M,NormedSpace.exp_zero]; rfl
  rw [h0,he,Matrix.mul_one,hρ.2,Complex.one_re,show f t = _ from hk X]
  exact kraus_le hρ hu hv hx hw


end Barrier.Production

