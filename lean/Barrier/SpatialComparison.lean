import Barrier.PatchThreshold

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


def comparisonCost (periodic : Bool) (loc : S → Point μ L) (P Q : Finset S) (w : ℝ) (m : ℕ) :=
  (errorScale μ P + 2*m) * Real.exp (-decayRate μ * w) +
    potentialCost μ (region periodic loc Q w) (region periodic loc P w) w 1 m

def physicalCost (periodic : Bool) (loc : S → Point μ L) (R P Q : Finset S) (w : ℝ) (m : ℕ) :=
  (errorScale μ P + 2*m) * Real.exp (-decayRate μ * w) +
    potentialCost μ (region periodic loc Q w ∩ R) (region periodic loc P w ∩ R) w 1 m

/-- Uniform proper-patch comparison, including inactive sites of arbitrary dimension. -/
theorem physical_comparison {R : Finset S} (hl : Physical μ L periodic loc h R)
    (hP : P ⊆ R) (hQ : Q ⊆ R)
    (hw : μ.r ≤ w) (hq : region periodic loc Q (2*w) ∩ R ⊆ P)
    {m : ℕ} (hm : patchThreshold μ w ≤ m) {ρ : Alg d} (hρ : State ρ) :
    let p : ℝ := 2*m
    let K := μ.β • energy h
    ∃ V : Alg d, Supported d Qᶜ V ∧ V.IsHermitian ∧ State (gibbs 1 (K+V)) ∧
      IsStrictlyPositive (gibbs 1 (K+V)) ∧
      traceNorm (ρ - gibbs 1 (K+V)) ≤ 4*p*avoid p K P (target p K ρ) +
        physicalCost periodic loc R P Q w m := by
  have := config_ne d
  intro p K
  have hw1 := μ.range_ge.trans hw
  have hw0 := zero_le_one.trans hw1
  obtain ⟨hm',hr,hs,hd,ht,hv⟩ := patch_conditions μ hw1 hm
  have hu := clip_contains periodic loc hP hw0
  have hi : region periodic loc (region periodic loc Q w ∩ R) w ∩ R ⊆ P := by
    rw [two_mul] at hq
    exact (Finset.inter_subset_inter (region_trans Finset.inter_subset_left)
      (Finset.Subset.refl R)).trans hq
  have hq' := Finset.inter_subset_inter (region_mono periodic loc Q hw) (Finset.Subset.refl R)
  have hs' : (m:ℝ)*(2*(1/(2*(m:ℝ)))) = 1 := by
    have hm0 := zero_lt_one.trans hm'
    field_simp
  obtain ⟨Y,F,hy,_,hf,hf',hb,hb',he,hlog⟩ := spatial_regular hl hP hw0 hm' hd hρ
  obtain ⟨V,hV,hv',hc⟩ := spatial_potential hl hu hw hr hs ht hv Finset.inter_subset_right hQ hi hq' hs'
    hy hf hf' hb hb' rfl hlog
  obtain ⟨hg,hg'⟩ := gibbs_faithful ((energy_herm h μ.β).add hv')
  refine ⟨V,hV,hv',hg,hg',?_⟩
  have hu' := (trace_triangle _ _).trans (add_le_add he hc)
  rw [sub_add_sub_cancel,add_assoc] at hu'
  exact hu'

/-- Section 7, comparison from weighted distance. The exterior correction may be
chosen to avoid any Q whose 2w-neighborhood lies in P. All costs are explicit. -/
theorem spatial_comparison (hl : LocalBounds μ L periodic loc h)
    (hw : μ.r ≤ w) (hq : region periodic loc Q (2*w) ⊆ P)
    {m : ℕ} (hm : patchThreshold μ w ≤ m) {ρ : Alg d} (hρ : State ρ) :
    let p : ℝ := 2*m
    let K := μ.β • energy h
    ∃ V : Alg d, Supported d Qᶜ V ∧ V.IsHermitian ∧ State (gibbs 1 (K+V)) ∧
      IsStrictlyPositive (gibbs 1 (K+V)) ∧
      traceNorm (ρ - gibbs 1 (K+V)) ≤ 4*p*avoid p K P (target p K ρ) +
        comparisonCost periodic loc P Q w m := by
  simpa only [physicalCost,comparisonCost,Finset.inter_univ] using
    physical_comparison (physical_all hl) (Finset.subset_univ P) (Finset.subset_univ Q)
      hw (by simpa only [Finset.inter_univ] using hq) hm hρ

end Schatten
end Barrier

