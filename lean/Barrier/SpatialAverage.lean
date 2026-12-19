import Barrier.ExteriorGibbs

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


def avgCost (μ : Micro) (I U : Finset S) (w v : ℝ) :=
  (I.card : ℝ)*μ.dim^2 * (evolutionCost v (w+8*regionSize (uniformBounds μ) U+1) *
    Real.exp (-decayRate μ * w / 4))

theorem spatial_average {R : Finset S} (hl : Physical μ L periodic loc h R) (hu : P ⊆ U)
    (hw : μ.r ≤ w) (hr : |s| ≤ s₀ (uniformBounds μ)) (hs : |s| ≤ 1)
    (ht : (2*w+1) * |s| * adCost (uniformBounds μ) * 4 ≤ 1/2)
    (hv : 4*ballScale μ w * |s| ≤ v)
    (hI : I ⊆ R) (hi : region periodic loc I w ∩ R ⊆ P)
    {B Y F : Alg d} (hy : Supported d Pᶜ Y) (hf : Supported d Uᶜ F)
    (hb : IsStrictlyPositive B)
    (hg : B = boltz s (centered h μ.β U) * Y * boltz s (centered h μ.β U))
    (hlog : ‖-CFC.log B-F‖ ≤ w + 8*regionSize (uniformBounds μ) U + 1)
    (t : ℝ) (htt : t ∈ Icc (0:ℝ) 1) :
    let T := cocycle (-CFC.log B) ((2*s) • centered h μ.β U) t
    ‖T-averageOut I T‖ ≤ avgCost μ I U w v := by
  have := config_ne d
  intro T
  have hw0 := zero_le_one.trans (μ.range_ge.trans hw)
  have hb0 : 0 ≤ ballScale μ w := by
    have hj := zero_le_one.trans (uniformBounds μ).hJ
    unfold ballScale
    positivity
  have hv0 : 0 ≤ v := le_trans (by positivity) hv
  have hm := regionSize_nonneg (uniformBounds μ) U
  unfold avgCost
  refine avg_close (fun x hx a b => unit_influence (fun X hX hU => ?_) a b)
    (by unfold evolutionCost; positivity) (fun y hy => hl.dim y (hI hy))
  have hx' : region periodic loc {x} w ∩ R ⊆ P := by
    intro y hy'
    obtain ⟨z,hz,hzy⟩ := mem_region.mp (Finset.mem_inter.mp hy').1
    exact hi (Finset.mem_inter.mpr ⟨mem_region.mpr ⟨z,by rwa [Finset.mem_singleton.mp hz],hzy⟩,
      (Finset.mem_inter.mp hy').2⟩)
  have hz : (t:ℂ)*Complex.I ∈ vertical 0 := by
    simp [vertical,abs_of_nonneg htt.1,htt.2]
  exact cocycle_comm B (centered_herm _ _ _) s t X
    (spatial_evolution hl hu hw hr hs ht hv (hI hx) hx' hX hU hy hf hb hg hlog hz)

theorem region_centered_bound {β : ℝ} {b : Bounds} {n : ℕ}
    (hh : Bounded {b with d₀ := n} β h) (hi : I ⊆ U)
    (hs : |s| ≤ 1) :
    ‖(2*s) • centered h β I‖ ≤ 2*regionSize b U := by
  have hj := zero_le_one.trans b.hJ
  rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  apply mul_le_mul (mul_le_of_le_one_right (by norm_num) hs) _ (norm_nonneg _) (by norm_num)
  apply (centered_norm hh _).trans
  apply le_add_of_le_of_nonneg _ (by positivity)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by exact_mod_cast Finset.card_le_card hi) (Nat.cast_nonneg _)) hj

end Schatten
end Barrier

