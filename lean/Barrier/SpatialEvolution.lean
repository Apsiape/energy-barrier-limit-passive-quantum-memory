import Barrier.EvolutionCost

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
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

open scoped ComplexConjugate
open TwoD.B
variable {d : Sites S} {P U : Finset S} {s : ℝ}

variable {μ : Micro} {L : ℕ} {periodic : Bool} {loc : S → Point μ L}
variable {h : Interaction d}

def ballScale (μ : Micro) (w : ℝ) :=
  (siteVolume μ ⌊w⌋₊ : ℝ) * (uniformBounds μ).I₀ * (uniformBounds μ).J₀

theorem ball_scale (hl : LocalBounds μ L periodic loc h) (x : S) (w : ℝ) :
    let b := uniformBounds μ
    ((region periodic loc {x} w).card : ℝ) * b.I₀ * b.J₀ ≤ ballScale μ w := by
  intro b
  have hb := zero_le_one.trans b.hJ
  have ht : (region periodic loc {x} w).card ≤ siteVolume μ ⌊w⌋₊ := by
    apply site_count hl _ (loc x)
    intro y hy k
    obtain ⟨z,hz,he⟩ := mem_region.mp hy
    rw [Finset.mem_singleton.mp hz] at he
    exact Nat.le_floor (he k)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by exact_mod_cast ht) (Nat.cast_nonneg _)) hb

/-- Agreement of local evolutions. Only containment of the radius-w ball is needed.
The bound is uniform when the product of s with the ball volume is bounded. -/
theorem spatial_evolution {R : Finset S} (hl : Physical μ L periodic loc h R) (hu : P ⊆ U)
    {w v : ℝ} (hw : μ.r ≤ w) (hr : |s| ≤ s₀ (uniformBounds μ)) (hs : |s| ≤ 1)
    (ht : (2*w+1) * |s| * adCost (uniformBounds μ) * 4 ≤ 1/2)
    (hv : 4*ballScale μ w * |s| ≤ v)
    {x : S} (hR : x ∈ R) (hq : region periodic loc {x} w ∩ R ⊆ P)
    {X B Y F : Alg d} (hx : Supported d {x} X) (hn : X ∈ unitary (Alg d))
    (hy : Supported d Pᶜ Y) (hf : Supported d Uᶜ F)
    (hb : IsStrictlyPositive B)
    (hg : B = boltz s (centered h μ.β U) * Y * boltz s (centered h μ.β U))
    (hlog : ‖-CFC.log B-F‖ ≤ w + 8*regionSize (uniformBounds μ) U + 1)
    {z : ℂ} (hz : z ∈ vertical 0) :
    ‖fullPath B (centered h μ.β U) s X z-X‖ ≤
      evolutionCost v (w + 8*regionSize (uniformBounds μ) U + 1) *
        Real.exp (-decayRate μ * w / 4) := by
  have := config_ne d
  let b := uniformBounds μ
  let Q := region periodic loc {x} w ∩ R
  let a := active h U
  have hh := (active_local hl.bounds U).toBounded
  have hj := zero_le_one.trans b.hJ
  have hq' : (Q.card : ℝ) * b.I₀ * b.J₀ ≤ ballScale μ w := by
    apply le_trans _ (ball_scale hl.bounds x w)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by exact_mod_cast Finset.card_le_card (show Q ⊆ region periodic loc {x} w from
        Finset.inter_subset_left)) (Nat.cast_nonneg _)) hj
  have hm : 4*boundary a μ.β Q * |s| ≤ v := by
    apply le_trans _ hv
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      ((boundary_card hh Q).trans hq') (by norm_num)) (abs_nonneg _)
  have hw1 := μ.range_ge.trans hw
  have hw0 := zero_le_one.trans hw1
  have hb0 := boundary_nonneg a μ.β Q
  have hv0 : 0 ≤ v := le_trans (by positivity) hm
  have hr0 := regionSize_nonneg b U
  have ht' : ‖inside a μ.β Q‖ ≤ regionSize b U := by
    rw [show inside a μ.β Q = centered h μ.β Q from active_inside (hq.trans hu)]
    apply (centered_norm hl.bounds.toBounded Q).trans
    apply le_add_of_le_of_nonneg _ (by positivity)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by exact_mod_cast Finset.card_le_card (hq.trans hu)) (Nat.cast_nonneg _)) hj
  have hc : lipCost s (4*boundary a μ.β Q * |s|) (inside a μ.β Q) B F ≤
      (1+6*(w+8*regionSize b U+1))*Real.exp v := by
    unfold lipCost
    apply mul_le_mul _ (Real.exp_le_exp.mpr hm) (Real.exp_pos _).le (by positivity)
    have hh' := mul_le_of_le_one_left (norm_nonneg (inside a μ.β Q)) hs
    change ‖-CFC.log B-F‖ ≤ w + 8*regionSize b U + 1 at hlog
    linarith
  obtain ⟨j,hj',hj''⟩ := layer_depth μ hw
  let l := clip_layers (h := a) hl.live (site_layers (active_local hl.bounds U) x hj')
  refine evolution_cost hw0 hv0 (by positivity) hc hm hj''
    (fullPath_two B (centered_herm _ _ _) hn s hz.1) ?_
  intro δ hd hd' hsmall
  have he : μ.β • energy a = centered h μ.β U := active_center _ _ _
  rw [← he] at hg ⊢
  exact site_agreement hh l (Finset.mem_inter.mpr ⟨site_start _ _ _,hR⟩) hq hu (he.symm ▸ centered_support h μ.β U)
    hx hn hy hf hb hg hw1 hr ht hd hd' hsmall hz

end Schatten
end Barrier

