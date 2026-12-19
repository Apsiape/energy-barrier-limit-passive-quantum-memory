import Barrier.BoxCount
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

theorem volume_mono (μ : Micro) (hs : s ≤ u) (ht : t ≤ k) : volume μ s t ≤ volume μ u k := by
  unfold volume
  gcongr

variable {p V : ℝ}

structure Parameters (μ : Micro) (w : ℕ) (p V : ℝ) : Prop where
  ready : Ready (planarLayout μ) μ w V
  power : 1 < p
  short : 1/p ≤ (planarLayout μ).duration μ
  halfTime : 1/p ≤ 1/2
  plane : μ.D = 2

theorem Parameters.width (q : Parameters μ w p V) : 0 < w := by
  have := q.ready.scale.positive
  omega

theorem Parameters.rectangle (q : Parameters μ w p V)
    (hh : Physical μ L periodic loc h R) (i : Bool) (a b : Fin L) (s t : ℕ)
    (hv : (volume μ (s+2*w) (t+2*w):ℝ) * μ.z ≤ V) :
    ∃ Λ, Removes (box periodic loc R i a b s t) (box periodic loc R i a b (s+w) (t+w))
      p (1/p) (μ.β • energy h) 32 Λ := by
  have hc := box_cover periodic loc R i a b s t q.ready.scale
  apply q.ready.remove q.power q.short q.halfTime hc
    (box_lipschitz _ _ _ _ _ _ _ _) hh q.plane
  · apply le_trans _ hv
    have h₁ := Finset.card_le_card
      (box_rim periodic loc R i a b s t q.ready.scale (by omega : 204*(w/204) ≤ w))
    exact mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (h₁.trans (box_count q.plane hh _ _ _ _ _))) (Nat.cast_nonneg _)
  · intro z hz
    obtain ⟨h₁,h₂⟩ := mem_below.mp hz
    exact mem_below.mpr ⟨h₁,by omega⟩
  · rw [below_box]

end Barrier.Thermal.Band


