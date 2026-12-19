import Barrier.SpatialAverage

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

open NormedSpace


open TwoD.B
variable {d : Sites S} {P U : Finset S}

variable {μ : Micro} {L : ℕ} {periodic : Bool} {loc : S → Point μ L}
variable {h : Interaction d} {Q I : Finset S} {w s v : ℝ}


def potentialCost (μ : Micro) (I U : Finset S) (w v : ℝ) (m : ℕ) :=
  2*((m:ℝ)*(1+10*(w+8*regionSize (uniformBounds μ) U+1))+2)*avgCost μ I U w v

/-- The exterior-potential lemma on a general pair of nested patches. -/
theorem spatial_potential {R : Finset S} (hl : Physical μ L periodic loc h R) (hu : P ⊆ U)
    (hw : μ.r ≤ w) (hr : |s| ≤ s₀ (uniformBounds μ)) (hs : |s| ≤ 1)
    (ht : (2*w+1) * |s| * adCost (uniformBounds μ) * 4 ≤ 1/2)
    (hv : 4*ballScale μ w * |s| ≤ v)
    (hI : I ⊆ R) (hQ : Q ⊆ R)
    (hi : region periodic loc I w ∩ R ⊆ P) (hq : region periodic loc Q μ.r ∩ R ⊆ I)
    {m : ℕ} (hm : (m:ℝ)*(2*s) = 1)
    {B Y F : Alg d} (hy : Supported d Pᶜ Y) (hf : Supported d Uᶜ F)
    (hf' : F.IsHermitian) (hb : IsStrictlyPositive B) (hρ : State (B^m))
    (hg : B = boltz s (centered h μ.β U) * Y * boltz s (centered h μ.β U))
    (hlog : ‖-CFC.log B-F‖ ≤ w + 8*regionSize (uniformBounds μ) U + 1) :
    ∃ V : Alg d, Supported d Qᶜ V ∧ V.IsHermitian ∧
      traceNorm (B^m - gibbs 1 (μ.β • energy h + V)) ≤ potentialCost μ I U w v m := by
  let K (R : Finset S) := (2*s) • centered h μ.β R
  have hk (R : Finset S) : (K R).IsHermitian :=
    (centered_herm _ _ _).smul (by simp [IsSelfAdjoint])
  have hw' := zero_le_one.trans (μ.range_ge.trans hw)
  have hi' := ((clip_contains periodic loc hI hw').trans hi).trans hu
  have hq' := (clip_contains periodic loc hQ (zero_le_one.trans μ.range_ge)).trans hq
  have he := omitted_support hl (hq.trans hi')
  have hj : Supported d Qᶜ (K U - K I) := by
    have hd := support_scalar (supported_sub he (omitted_support hl hq)) (2*s)
    rwa [sub_sub_sub_cancel_right,smul_sub] at hd
  have hc : Supported d I (K U - (K U-K I)) := by
    rw [sub_sub_cancel]
    exact support_scalar (centered_support _ _ _) _
  have hb' : 0 ≤ regionSize (uniformBounds μ) U := regionSize_nonneg _ _
  have hk' : ‖K U‖ ≤ 2*regionSize (uniformBounds μ) U :=
    region_centered_bound (b := uniformBounds μ) (n := (wide μ d).dim) hl.bounds.toBounded (Finset.Subset.refl _) hs
  have hi'' : ‖K I‖ ≤ 2*regionSize (uniformBounds μ) U :=
    region_centered_bound (b := uniformBounds μ) (n := (wide μ d).dim) hl.bounds.toBounded hi' hs
  obtain ⟨Z,hz,hZ,ht'⟩ := exterior_gibbs hq' hb hρ (hk U) hf' ((hk U).sub (hk I))
    (support_mono hf (Finset.compl_subset_compl.mpr hi')) hj hc hlog
    (by linarith) ((norm_sub_le _ _).trans (by linarith))
    (spatial_average hl hu hw hr hs ht hv hI hi hy hf hb hg hlog)
  refine ⟨_,support_add he hz,((centered_herm _ _ _).sub (energy_herm _ _)).add hZ,?_⟩
  rw [← add_assoc,add_sub_cancel]
  unfold K at ht'
  rwa [smul_smul,hm,one_smul] at ht'

end Schatten
end Barrier

