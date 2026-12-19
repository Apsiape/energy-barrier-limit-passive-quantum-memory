import Barrier.Telescope

noncomputable section
open Matrix TwoD Filter Topology
open scoped Classical ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
    [DecidableEq A] [DecidableEq B] [DecidableEq S]

theorem continuous_traceNorm : Continuous (traceNorm (A := A)) := by
  have hc : Continuous (fun X : Op A => cfc Real.sqrt (Xᴴ * X)) := by
    exact Continuous.cfc_of_mem_nhdsSet (s := Set.univ) Real.sqrt (by simp)
      (by fun_prop : Continuous fun X : Op A => Xᴴ * X)
      (fun X => (posSemidef_conjTranspose_mul_self X).isHermitian)
      Real.continuous_sqrt.continuousOn
  have ht : Continuous (fun X : Op A => (trace X).re) := by
    simp only [trace, diag_apply]
    fun_prop
  exact ht.comp hc

theorem variation_self (X : Op A) : variation X X = 0 := by
  rw [variation,sub_self,traceNorm_psd PosSemidef.zero,trace_zero,Complex.zero_re,zero_div]

theorem tendsto_omega {α : Type} {l : Filter α} {f : α → ℝ} {t : ℝ}
    (d : ℝ) (hf : Tendsto f l (𝓝 t)) (ht : 0 ≤ t) :
    Tendsto (fun x => omegaD d (f x)) l (𝓝 (omegaD d t)) := by
  unfold omegaD
  have h : Tendsto (fun x => 1 + f x) l (𝓝 (1+t)) := tendsto_const_nhds.add hf
  exact ((tendsto_const_nhds.mul hf).mul tendsto_const_nhds).add
    (h.mul (Real.binEntropy_continuous.continuousAt.tendsto.comp
      (hf.div h (by linarith : 1+t ≠ 0))))

theorem cost_continuousOn : ContinuousOn (EC (A := A) (B := B)) {ρ | State ρ} := by
  intro ρ hρ
  have h : State ρ := hρ
  have hv : Continuous (variation ρ) :=
    (continuous_traceNorm.comp (continuous_const.sub continuous_id)).div_const _
  have hr : Continuous (radius ρ) :=
    (hv.mul (continuous_const.sub hv)).sqrt
  have hm := tendsto_omega (smaller A B)
    (hr.continuousWithinAt (x := ρ) (s := {σ | State σ})).tendsto (Real.sqrt_nonneg _)
  have hz : omegaD (smaller A B) (radius ρ ρ) = 0 := by
    simp [radius,variation_self,omegaD]
  rw [hz] at hm
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hm
  filter_upwards [self_mem_nhdsWithin] with σ hs
  rw [Real.dist_eq,abs_sub_comm]
  exact cost_continuity h hs

theorem faithful_path {ρ : Op A} (h : State ρ) :
    ∃ f : ℝ → Op A, Tendsto f (𝓝[>] 0) (𝓝 ρ) ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), State (f t) ∧ (f t).PosDef := by
  have := h.inhabited
  let d : ℝ := Fintype.card A
  have hd : 0 < d := by unfold d; exact_mod_cast (Fintype.card_pos (α := A))
  let f (t : ℝ) := (1-t) • ρ + (t/d) • (1 : Op A)
  refine ⟨f,?_,?_⟩
  · have ht : Continuous f := by unfold f; fun_prop
    simpa [f] using (ht.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0:ℝ) < 1 by norm_num))]
      with t ht ht'
    have ht₁ : 0 < t := ht
    have ht₂ : t < 1 := ht'
    have hp : (f t).PosDef :=
      PosDef.posSemidef_add (h.1.smul (sub_nonneg.mpr ht₂.le)) (PosDef.one.smul (div_pos ht₁ hd))
    refine ⟨⟨hp.posSemidef,?_⟩,hp⟩
    unfold f
    rw [trace_add,trace_smul,h.2,trace_smul,trace_one,
      Complex.real_smul,Complex.real_smul,mul_one]
    have he : (Fintype.card A : ℂ) = (d : ℂ) := by simp [d]
    rw [he,← Complex.ofReal_mul,div_mul_cancel₀ _ hd.ne',← Complex.ofReal_add,
      sub_add_cancel,Complex.ofReal_one]

theorem costAt_faithful {K : ℝ} (hk : 0 < K) {ρ : Op (A × S × B)} (h : State ρ)
    (hb : ∀ σ : Op (A × S × B), State σ → σ.PosDef → CostAt K σ) :
    CostAt K ρ := by
  obtain ⟨f,hf,hp⟩ := faithful_path h
  have hu : Continuous (ends (A := A) (S := S) (B := B)) := by
    apply continuous_matrix
    intro i j
    simp only [ends,of_apply]
    fun_prop
  have hv : Continuous (fun X : Op (A × S × B) => dropR (dropL X)) := by
    apply continuous_matrix
    intro i j
    simp only [dropR, dropL, of_apply]
    fun_prop
  have hg : Tendsto f (𝓝[>] 0) (𝓝[{σ | State σ}] ρ) :=
    tendsto_nhdsWithin_iff.mpr ⟨hf,hp.mono fun _ ht => ht.1⟩
  have he := (cost_continuousOn.comp hu.continuousOn (s := {σ | State σ})
    (fun _ ht => State.outer ht) ρ h).tendsto.comp hg
  have hs := (H_continuousOn.comp hv.continuousOn (s := {σ | State σ})
    (fun _ ht => (State.right ht).left) ρ h).tendsto.comp hg
  have hx := (cmi_continuousOn ρ h).tendsto.comp hg
  intro k h₁
  have hr := hx.rpow_const (p := (1/4:ℝ)) (Or.inr (by norm_num))
  have hd : Tendsto (fun t => min 1 (K*k*cmi (f t) ^ (1/4:ℝ))) (𝓝[>] 0)
      (𝓝 (min 1 (K*k*cmi ρ ^ (1/4:ℝ)))) :=
    tendsto_const_nhds.min (tendsto_const_nhds.mul hr)
  have hn := h.cmi_nonneg
  have hm := tendsto_omega (smaller A B) hd (by positivity)
  exact le_of_tendsto_of_tendsto he ((hs.div_const k).add hm)
    (hp.mono fun t ht => hb (f t) ht.1 ht.2 k h₁)

end Barrier
