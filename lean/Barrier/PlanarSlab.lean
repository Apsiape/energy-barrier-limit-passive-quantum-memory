import Barrier.PlanarFrame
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

def slab (periodic : Bool) (loc : S → Point μ L) (R : Finset S) (i : Bool)
    (a : Fin L) (s : ℕ) :=
  R.filter fun z => distAxis periodic a (loc z (fixed μ i)) ≤ s

theorem slab_area (hD : μ.D = 2) (hh : Physical μ L periodic loc h R)
    (hL : (L:ℝ) ≤ 4*H) (i : Bool) (a : Fin L) (s : ℕ) :
    ((slab periodic loc R i a s).card:ℝ) ≤ area μ*H^2 := by
  have hx : ((L-1+1:ℕ):ℝ) ≤ 5*H := by
    have ha := a.isLt
    rw [Nat.sub_add_cancel (by omega : 1 ≤ L)]
    linarith [Nat.cast_nonneg (α := ℝ) L]
  apply le_trans _ (area_bound μ hx hx)
  apply Nat.cast_le.mpr
  apply le_trans _ (box_count hD hh i a a (L-1) (L-1))
  have hd (b : Fin L) : distAxis periodic a b ≤ L-1 := distAxis_le (by omega) (by omega)
  exact Finset.card_le_card fun z hz => mem_box.mpr
    ⟨(Finset.mem_filter.mp hz).1,hd _,hd _⟩

theorem Valid.slab_distance (q : Valid μ w p H C)
    (hh : Physical μ L periodic loc h R) (T : Tests d) {ρ : Alg d} (hρ : State ρ)
    (hL : (L:ℝ) ≤ 4*H) (hJ : J ⊆ slab periodic loc R i a (standard w)) :
    estimate μ H C p T (μ.β • energy h) ρ J
      (slab periodic loc R i a (transverse w H)) := by
  have hs : standard w+depth H*w ≤ transverse w H := by
    unfold transverse reach
    rw [Nat.succ_mul (depth H) w]
    omega
  have hn : ((L-1:ℕ):ℝ) ≤ 4*H := (Nat.cast_le.mpr (Nat.sub_le L 1)).trans hL
  have tr := q.parameters.slab_tree hh (by decide : 2 ≤ 4) hs (depth_ok q.positive hn)
    (U := slab periodic loc R i a (transverse w H)) (i := i) (a := a)
    (fun _ hz he => Finset.mem_filter.mpr ⟨hz,he⟩)
    (size_bound μ hL q.fits) (J := J) (fun _ hz => Finset.mem_filter.mp (hJ hz))
  exact q.estimate_of_tree hh T hρ tr (fun _ hz => (Finset.mem_filter.mp hz).1)
    (slab_area q.parameters.plane hh hL _ _ _) (by omega)
    (Nat.le_add_left _ _)

end PlanarScale

end Barrier.Thermal.Band


