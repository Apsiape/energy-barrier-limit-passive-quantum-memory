import Barrier.FrameChild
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

namespace Frame
variable {E : Bool → Bool → Fin L} {d₁ d₂ : Bool} {z : S}

def branch (μ : Micro) (s u w j : ℕ) :=
  4*volume μ (trim s w+1) (trim s w+1)+(j+1)*charge μ u w

theorem tree (q : Parameters μ w p V) (hh : Physical μ L periodic loc h R)
    (hE : sizes E n) (hu : reach s w+(j+1)*w ≤ u) (hn : n ≤ 2^j)
    (ht : frame periodic loc R E s u ⊆ U)
    (hv : (volume μ (u+2*w) (n+2*w):ℝ)*μ.z ≤ V)
    (hJ : J ⊆ frame periodic loc R E s s) :
    PartitionTree U 4 p (μ.β • energy h) 32 J (j+1) (branch μ s u w j) := by
  have hr : reach s w ≤ u := by omega
  have hs : s ≤ u := by unfold reach at hr; omega
  choose Λ hΛ using face_map q hh hE hr hv
  refine .node (k := (j+1)*charge μ u w) (indices periodic E s w)
    (face periodic loc R E s w 0) (face periodic loc R E s w w) Λ
    (cover q.width hJ) (Finset.inter_subset_left.trans (hJ.trans ((frame_mono hs).trans ht)))
    ?_ (indices_card _ _ _ _) ?_
    (fun _ hi _ hi' hne => face_disjoint q.width hi hi' hne) (fun v _ => hΛ v)
    (fun _ hi => face_tree q hh hE hu hn ht hv hi)
  · exact Nat.add_le_add_right ((Finset.card_le_card Finset.inter_subset_right).trans
      (corner_count q.plane hh E _)) _
  · intro v _
    exact box_mono (Nat.le_add_right _ _) (Nat.le_add_right _ _)

end Frame

end Barrier.Thermal.Band


