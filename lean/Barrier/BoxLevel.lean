import Barrier.AxisWindows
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

/-- Radius beyond the two coordinate intervals of a rectangle. -/
def boxLevel (periodic : Bool) (loc : S → Point μ L) (i : Bool) (a b : Fin L)
    (s t : ℕ) (x : S) : ℕ :=
  max (distAxis periodic a (loc x (fixed μ i)) - s)
    (distAxis periodic b (loc x (fixed μ (!i))) - t)

def box (periodic : Bool) (loc : S → Point μ L) (R : Finset S)
    (i : Bool) (a b : Fin L) (s t : ℕ) :=
  below R (boxLevel periodic loc i a b s t) 0

theorem mem_box {z : S} :
    z ∈ box periodic loc R i a b s t ↔ z ∈ R ∧
      distAxis periodic a (loc z (fixed μ i)) ≤ s ∧
      distAxis periodic b (loc z (fixed μ (!i))) ≤ t := by
  rw [box,mem_below,boxLevel, max_le_iff]
  exact and_congr_right fun _ => by omega

theorem below_box (periodic : Bool) (loc : S → Point μ L) (R : Finset S)
    (i : Bool) (a b : Fin L) (s t w : ℕ) :
    below R (boxLevel periodic loc i a b s t) w = box periodic loc R i a b (s+w) (t+w) := by
  ext z
  rw [mem_box,mem_below,boxLevel, max_le_iff]
  exact and_congr_right fun _ => by omega

theorem box_mono (hs : s ≤ u) (ht : t ≤ k) :
    box periodic loc R i a b s t ⊆ box periodic loc R i a b u k :=
  fun _ hz => let h := mem_box.mp hz
              mem_box.mpr ⟨h.1,h.2.1.trans hs,h.2.2.trans ht⟩

theorem box_lipschitz (periodic : Bool) (loc : S → Point μ L) (R : Finset S)
    (i : Bool) (a b : Fin L) (s t : ℕ) :
    Lipschitz periodic loc R (boxLevel periodic loc i a b s t) := by
  intro z _ y _ k hk
  have h (c : Fin L) (j : Fin μ.D) :
      distAxis periodic c (loc z j) ≤ distAxis periodic c (loc y j) + k := by
    apply (axis_tri _ _ (loc y j) _).trans
    exact Nat.add_le_add_left (by rw [axis_symmetric];exact hk j) _
  unfold boxLevel
  have := h a (fixed μ i)
  have := h b (fixed μ (!i))
  omega

def boxLines (i : Bool) (a b : Fin L) (s t g r : ℕ) :=
  (levels g).biUnion fun k => axisWindow i a s k r ∪ axisWindow (!i) b t k r

theorem levels_bound (hk : k ∈ levels g) : 96*g ≤ k ∧ k ≤ 204*g := by
  simp [levels] at hk
  omega

theorem levels_card (g : ℕ) : (levels g).card ≤ 8 := by
  unfold levels
  iterate 7
    refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
  simp

theorem boxLines_card (i : Bool) (a b : Fin L) (s t g r : ℕ) :
    (boxLines i a b s t g r).card ≤ 8*(4*(2*r+1)+4*(2*r+1)) := by
  refine (Finset.card_biUnion_le_card_mul _ _ _ ?_).trans
    (Nat.mul_le_mul_right _ (levels_card g))
  intro k _
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add (axisWindow_card _ _ _ _ _)
    (axisWindow_card _ _ _ _ _))

end Barrier.Thermal.Band


