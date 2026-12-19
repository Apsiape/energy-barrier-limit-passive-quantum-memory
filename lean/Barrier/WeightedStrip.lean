import Barrier.WeightedAction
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

set_option maxHeartbeats 600000 in
theorem action_atom (hk : K.IsHermitian) (hc : 0 < C) (hs : 0 < s) (hs' : s ≤ 1/2)
    (hl : ∀ X, ‖Λ X‖ ≤ C*‖X‖)
    (hr : ∀ X, TwoD.hs (Λ X * flow K (1/2)) ≤ C*TwoD.hs (X * flow K (1/2)))
    (hp : 1 < p) (hsp : s*p = 1) (hx : Atom p X) :
    sn p (action Λ K s X) ≤ C := by
  have hpq := Real.HolderConjugate.conjExponent hp
  have hq : (1-s)*Real.conjExponent p = 1 := by
    have ht : s = p⁻¹ := eq_inv_of_mul_eq_one_left hsp
    rw [ht,show 1-p⁻¹ = (Real.conjExponent p)⁻¹ by linarith [hpq.inv_add_inv_eq_one],
      inv_mul_cancel₀ hpq.symm.pos.ne']
  apply sn_lem hp
  intro Y hy
  obtain ⟨f,hf,df,bf,af⟩ := analytic_curve hpq.pos hs hx
  obtain ⟨g,hg,dg,bg,ag⟩ := analytic_curve hpq.symm.pos (show 0 < 1-s by linarith) hy
  let F := fun z => trace (action Λ K z (f z) * g (1-z))
  have hF : Differentiable ℂ F :=
    (trCLM A).differentiable.comp
      (((Λ.differentiable.comp (df.mul (flow_strip hk.neg).holo)).mul (flow_strip hk).holo).mul
        (dg.comp ((differentiable_const _).sub differentiable_id)))
  have hb : BddAbove ((norm ∘ F) '' verticalClosedStrip 0 (1/2)) := by
    obtain ⟨b,hb⟩ := action_bound hk Λ
    refine ⟨‖trCLM A‖*b,?_⟩
    rintro _ ⟨z,hz,rfl⟩
    change z.re ∈ Icc (0:ℝ) (1/2) at hz
    apply ((trCLM A).le_opNorm (action Λ K z (f z) * g (1-z))).trans
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have hzg : 0 ≤ (1-z).re := by simp; linarith [hz.2]
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (bg _ hzg)).trans
      (hb z hz _ (bf _ hz.1)))
  have he (z : ℂ) (hz : z.re = 0 ∨ z.re = 1/2) : ‖F z‖ ≤ C := by
    rcases hz with hz|hz
    · have hY := ag (1-z) 1 (by simp [hz]) (by simp [hz,hq])
      exact (trace_endpoint hY _).trans (action_near hk hl hc hz (bf z hz.ge))
    have hX := af z 2 (by linarith) (by rw [hsp,hz]; norm_num)
    have hY := ag (1-z) 2 (by simp [hz]; norm_num) (by rw [hq]; simp [hz]; norm_num)
    exact (Kim.cs _ _).trans ((mul_le_of_le_one_right (hs_nn _) (hs_endpoint hY)).trans
      (action_far hk hr hc hz (hs_endpoint hX)))
  have he' := strip_max hF.diffContOnCl hb hc he (z := (s:ℂ)) ⟨hs.le,hs'⟩
  unfold F at he'
  rwa [hf,← Complex.ofReal_one,← Complex.ofReal_sub,hg] at he'

end Schatten
end Barrier


