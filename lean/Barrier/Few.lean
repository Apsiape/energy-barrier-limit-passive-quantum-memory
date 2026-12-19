import Barrier.FewRate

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

theorem paired_formation_continuous {ζ : Op (C × D)} (hz : State ζ) :
    ContinuousOn (fun ρ : Op (A × B) => EF (paired ρ ζ)) {ρ | State ρ} := by
  intro ρ hρ
  have h : State ρ := hρ
  have hv : Continuous (variation ρ) :=
    (continuous_traceNorm.comp (continuous_const.sub continuous_id)).div_const _
  have hr : Continuous (radius ρ) :=
    (hv.mul (continuous_const.sub hv)).sqrt
  have hm := tendsto_omega (smaller A B)
    (hr.continuousWithinAt (x := ρ) (s := {σ | State σ})).tendsto (Real.sqrt_nonneg _)
  have hz' : omegaD (smaller A B) (radius ρ ρ) = 0 := by
    simp [radius,variation_self,omegaD]
  rw [hz'] at hm
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hm
  filter_upwards [self_mem_nhdsWithin] with σ hs
  rw [Real.dist_eq,abs_sub_comm]
  exact formation_continuity h hs hz

theorem replace_one {ρ : Op (A × S × B)} {ζ : Op (C × D)}
    (h : State ρ) (hz : State ζ) :
    EF (paired (joinLeft ρ) ζ) - EF (paired (dropL ρ) ζ) ≤ fewError ρ := by
  obtain ⟨f,hf,hp⟩ := faithful_path h
  have hu : Continuous (joinLeft (A := A) (S := S) (B := B)) := by
    apply continuous_matrix
    intro i j
    simp only [joinLeft,submatrix_apply]
    fun_prop
  have hv : Continuous (dropL (A := A) (B := S × B)) := by
    apply continuous_matrix
    intro i j
    simp only [dropL,of_apply]
    fun_prop
  have hg : Tendsto f (𝓝[>] 0) (𝓝[{σ | State σ}] ρ) :=
    tendsto_nhdsWithin_iff.mpr ⟨hf,hp.mono fun _ ht => ht.1⟩
  have he := ((paired_formation_continuous hz).comp hu.continuousOn (s := {σ | State σ})
    (fun _ ht => State.joinLeft ht) ρ h).tendsto.comp hg
  have hs := ((paired_formation_continuous hz).comp hv.continuousOn (s := {σ | State σ})
    (fun _ ht => State.right ht) ρ h).tendsto.comp hg
  have hx := (cmi_continuousOn ρ h).tendsto.comp hg
  have hr := hx.rpow_const (p := (1/8:ℝ)) (Or.inr (by norm_num))
  exact le_of_tendsto_of_tendsto (he.sub hs)
    (hr.const_mul (8 * (1 + Real.log (Fintype.card (A × S)))))
    (hp.mono fun t ht => replace_faithful ht.1 ht.2 hz)

theorem discard_left (A S : Type) [Fintype A] [Fintype S] [DecidableEq A] [DecidableEq S] :
    ∃ F : Channel (A × S) S, ∀ X, F.act X = dropL X := by
  let K (i : A) := (1 : Op (A × S)).submatrix (Prod.mk i) id
  have hi : ∑ i, (K i)ᴴ * K i = 1 := by
    ext ⟨a,s⟩ ⟨b,t⟩
    simp [K,Matrix.sum_apply,Matrix.mul_apply,Matrix.one_apply,ite_and,mul_ite]
  refine ⟨Example.packChannel K hi,fun X => ?_⟩
  rw [Example.pack_act]
  ext i j
  simp [dropL,K,Matrix.sum_apply,Matrix.mul_apply,Matrix.one_apply,ite_mul,mul_ite]

theorem discard_formation {ρ : Op (A × S × B)} {ζ : Op (C × D)} (h : State ρ) (hz : State ζ) :
    EF (paired (dropL ρ) ζ) ≤ EF (paired (joinLeft ρ) ζ) := by
  obtain ⟨F,hf⟩ := discard_left A S
  have he : liftLeft F (joinLeft ρ) = dropL ρ := by
    ext i j
    simp [liftLeft,swap,extend,hf,dropL,joinLeft]
  rw [← he]
  exact h.joinLeft.paired_left_channel hz F

end Barrier


