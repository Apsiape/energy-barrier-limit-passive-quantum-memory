import Barrier.TreeRate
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

def ordered (E : Bool → Bool → Fin L) := ∀ i, (E i false).val ≤ (E i true).val

theorem span_le {e : Bool → Fin L} (ho : (e false).val ≤ (e true).val)
    (he : (e true).val ≤ (e false).val+n) (hx : span periodic e s x) :
    distAxis periodic (e false) x ≤ n+s := by
  rcases hx with ⟨j,hj⟩|⟨h₁,h₂⟩
  · have hj' : distAxis periodic (e false) (e j) ≤ n := by
      apply distAxis_le <;> cases j <;> omega
    exact (axis_tri _ _ (e j) _).trans (Nat.add_le_add hj' hj)
  · exact distAxis_le (by omega) (by omega)

theorem frame_axis (ho : ordered E) (he : sizes E n) (hs : s ≤ u)
    (hz : z ∈ frame periodic loc R E s u) (i : Bool) :
    distAxis periodic (E i false) (loc z (fixed μ i)) ≤ n+u := by
  obtain ⟨_,k,hx,hy⟩ := mem_frame.mp hz
  rcases (show i=k ∨ i=(!k) by cases i <;> cases k <;> simp) with rfl|rfl
  · exact span_le (ho _) (he _) (Or.inl hx)
  · exact (span_le (ho _) (he _) hy).trans (Nat.add_le_add_left hs _)

theorem frame_area (hD : μ.D = 2) (hh : Physical μ L periodic loc h R)
    (ho : ordered E) (he : sizes E n) (hs : s ≤ u)
    (hn : (n:ℝ) ≤ 4*H) (hu : ((u+2*w+1:ℕ):ℝ) ≤ H) :
    ((frame periodic loc R E s u).card:ℝ) ≤ area μ*H^2 := by
  have ht : ((n+u+1:ℕ):ℝ) ≤ 5*H := by push_cast at hu ⊢; linarith [Nat.cast_nonneg (α := ℝ) w]
  apply le_trans _ (area_bound μ ht ht)
  apply Nat.cast_le.mpr
  apply le_trans _ (box_count hD hh true (E true false) (E false false) (n+u) (n+u))
  exact Finset.card_le_card fun z hz => mem_box.mpr
    ⟨(mem_frame.mp hz).1,frame_axis ho he hs hz true,frame_axis ho he hs hz false⟩

end PlanarScale

end Barrier.Thermal.Band


