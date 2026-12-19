import Barrier.StripSplit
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

variable {p V : ℝ} {l n m j : ℕ}

def charge (μ : Micro) (u w : ℕ) := 3*volume μ u (8*w)

theorem trim_count (q : Parameters μ w p V) (hh : Physical μ L periodic loc h R)
    (hl : l+n < L) (hs : s ≤ u) :
    (trimmings periodic loc R i a s w hl).card ≤ charge μ u w := by
  have hc (b : Fin L) : (box periodic loc R i a b s (8*w)).card ≤ volume μ u (8*w) :=
    (box_count q.plane hh _ _ _ _ _).trans (volume_mono _ hs le_rfl)
  unfold trimmings charge
  refine (Finset.card_union_le _ _).trans ?_
  apply (Nat.add_le_add ((Finset.card_union_le _ _).trans (Nat.add_le_add (hc _) (hc _)))
    (hc _)).trans
  omega

theorem short_strip (q : Parameters μ w p V) (hh : Physical μ L periodic loc h R)
    (hl : l+n < L) (hs : s ≤ u) (hn : n ≤ 8*w)
    (ht : strip periodic loc R i a u l n ⊆ U) :
    PartitionTree U m p (μ.β • energy h) 32 (strip periodic loc R i a s l n) j
      ((j+1)*charge μ u w) := by
  refine .leaf ((strip_mono hs le_rfl le_rfl).trans ht) ?_
  have hc := (Finset.card_le_card (strip_box (periodic := periodic) (loc := loc) (R := R)
    (i := i) (a := a) (s := s) hl)).trans
    ((box_count q.plane hh _ _ _ _ _).trans (volume_mono μ hs hn))
  apply hc.trans
  unfold charge
  rw [Nat.add_mul,one_mul]
  omega

end Barrier.Thermal.Band


