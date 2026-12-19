import Barrier.PathExtension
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

theorem trace_blocks (X Y : Op (A × S)) :
    trace (X*Y) = ∑ a, ∑ b, trace (block X a b * block Y b a) := by
  simp only [trace,diag_apply,Matrix.mul_apply,Fintype.sum_prod_type,block,of_apply]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem extend_dual {M D : SuperC S} (h : TraceDual M D) (ρ X : Op (A × S)) :
    trace (extend D ρ * X) = trace (ρ * extend M X) := by
  rw [trace_blocks,trace_blocks ρ]
  exact Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun b _ => h (block ρ a b) (block X b a)

def production (K : Op S) (M : SuperC S) (ρ : Op (A × S)) :=
  -(trace (ρ * extend M (QIT.mlog ρ + withSystem A K))).re

variable {d : Sites S} {b : Bath} {F : Tests d} {h : Interaction d} {μ : Micro}
  {n : ℕ} {periodic : Bool} {loc : S → Point μ n}
  {M : ℝ → SuperC (Config d)} {R : Propagator (Config d)}

def regular (b : Bath) (β : ℝ) (H : Alg d) (F : Tests d) (D : SuperC (Config d)) :=
  Frozen D ∧ GibbsStationary β H D ∧ Dominates b β H F D

/-- One instant where the frozen generator, the dissipation inequality and
the extensive entropy estimate hold together. -/
theorem pick_time (hl : LocalBounds μ n periodic loc h)
    (hd : Dynamics b μ.β (energy h) F M R) (ht : 0 < T)
    {ρ : Op (Config d × Config d)} (hρ : State ρ) (hp : ρ.PosDef) :
    ∃ t ∈ Ioo (0:ℝ) T, regular b μ.β (energy h) F (M t) ∧ State (path R ρ t) ∧
      (path R ρ t).PosDef ∧
      production (μ.β • energy h) (M t) (path R ρ t) ≤ allowance μ * (n:ℝ)^μ.D / T := by
  let K := withSystem (Config d) (μ.β • energy h)
  let f := path R ρ
  have ha := path_ac hd.evolves ht.le ρ
  have hs (t) (ht : t ∈ Icc (0:ℝ) T) : State (f t) :=
    path_state hρ (hd.channels 0 t le_rfl ht.1)
  have hh (t) (ht : t ∈ Icc (0:ℝ) T) : (f t).PosDef :=
    faithful_time (energy_herm h μ.β) hd ht.1 hρ hp
  have hac : AbsolutelyContinuousOnInterval (free K ∘ f) 0 T :=
    free_ac K (by rw [uIcc_of_le ht.le]; exact hs)
      (by rw [uIcc_of_le ht.le]; exact hh) ha
  have hc : ContinuousOn f (Icc (0:ℝ) T) := by
    simpa only [uIcc_of_le ht.le] using ha.continuousOn
  have hsub : Ioo (0:ℝ) T ⊆ Ici 0 := fun _ h => h.1.le
  have hr : ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) T),
      regular b μ.β (energy h) F (M t) ∧
        -deriv (free K ∘ f) t = production (μ.β • energy h) (M t) (f t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae_restrict_of_subset hsub hd.generator,
      ae_restrict_of_ae_restrict_of_subset hsub hd.floor,
      hd.evolves.forward 0 T le_rfl ht.le] with t ht hg hb hv
    obtain ⟨D,hD,hv⟩ := hv
    refine ⟨⟨hg.1,hg.2,hb⟩,?_⟩
    have he := (free_deriv K hs hh hc ht (path_deriv ρ hv)).deriv
    rw [he,payment,extend_dual (M := M t) hD]
    rfl
  obtain ⟨t,hu,⟨hw,he⟩,hy⟩ := choose_instant ht hac hr
  have hv := Ioo_subset_Icc_self hu
  refine ⟨t,hu,hw,hs t hv,hh t hv,?_⟩
  rw [he] at hy
  exact hy.trans (div_le_div_of_nonneg_right (extensive hl (hs 0 (left_mem_Icc.mpr ht.le))
    (hs T (right_mem_Icc.mpr ht.le))) ht.le)

end Barrier.Production

