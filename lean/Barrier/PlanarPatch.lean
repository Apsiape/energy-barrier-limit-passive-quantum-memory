import Barrier.PatchEnclosure
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
open TwoD TwoD.B
namespace Barrier.Thermal.Band
open Planar Schatten Visible
set_option linter.unusedSectionVars false
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S} {h : Interaction d}
variable {μ : Micro} {L : ℕ} {periodic : Bool} {loc : S → Point μ L}
variable {R P U : Finset S} {i : Bool} {a b x y : Fin L} {r s t u k g w : ℕ}

variable {p V : ℝ} {l n m j : ℕ} {J : Finset S}

namespace PlanarScale
open _root_.Barrier.Thermal.Band.Frame
variable {E : Bool → Bool → Fin L} {z : S} {H C : ℝ}

theorem estimate_mono (hH : 0 < H) (T : Tests d) {K ρ : Alg d}
    (hh : estimate μ H C p T K ρ J P) (hu : P ⊆ U) :
    estimate μ H C p T K ρ J U := by
  unfold estimate at *
  dsimp only at *
  exact hh.trans (min_le_min le_rfl
    (mul_le_mul_of_nonneg_left (patchCost_mono p T K hu _) (by positivity)))

/-- The piece lies in a frame (including a thin panel) or a slab extending
along the entire sample. The last set is the region available to the tests. -/
inductive Enclosure (periodic : Bool) (loc : S → Point μ L) (R : Finset S)
    (w : ℕ) (H : ℝ) (P U : Finset S) : Prop
  | sides (E : Bool → Bool → Fin L) (n : ℕ)
      (ho : ordered E) (he : sizes E n) (hn : (n:ℝ) ≤ 4*H)
      (hp : P ⊆ frame periodic loc R E (200*w) (200*w))
      (hu : frame periodic loc R E (standard w) (transverse w H) ⊆ U)
  | whole (i : Bool) (a : Fin L) (hL : (L:ℝ) ≤ 4*H)
      (hp : P ⊆ slab periodic loc R i a (200*w))
      (hu : slab periodic loc R i a (transverse w H) ⊆ U)

theorem Valid.patch_distance (q : Valid μ w p H C) (hh : Physical μ L periodic loc h R)
    (T : Tests d) {ρ : Alg d} (hρ : State ρ)
    (he : Enclosure periodic loc R w H P U) :
    estimate μ H C p T (μ.β • energy h) ρ (region periodic loc P (15*w) ∩ R) U := by
  cases he with
  | sides E n ho he hn hp hu =>
    exact estimate_mono q.positive T
      (q.frame_distance hh T hρ ho he hn (patch_frame _ hp)) hu
  | whole i a hL hp hu =>
    exact estimate_mono q.positive T
      (q.slab_distance hh T hρ hL (patch_slab _ hp)) hu

theorem planar_patch (hD : μ.D = 2) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c ≥ c₀, ∀ᶠ H : ℝ in atTop,
      let w := ⌈c*Real.log H⌉₊
      ∀ p : ℝ, 1 < p → 1/p ≤ timeLimit μ →
      ∀ {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
        {L : ℕ} {periodic : Bool} {loc : S → Point μ L} {h : Interaction d} {R P U : Finset S},
      Physical μ L periodic loc h R → Enclosure periodic loc R w H P U →
      ∀ (T : Tests d) {ρ : Alg d}, State ρ →
      estimate μ H (c+1) p T (μ.β • energy h) ρ (region periodic loc P (15*w) ∩ R) U := by
  obtain ⟨c₀,hc,hv⟩ := valid_eventually hD
  refine ⟨c₀,hc,fun c h => ?_⟩
  filter_upwards [hv c h] with H hH
  intro w p hp ht S _ _ d L periodic loc h R P U hh he T ρ hρ
  exact (hH p hp ht).patch_distance hh T hρ he

end PlanarScale

end Barrier.Thermal.Band


