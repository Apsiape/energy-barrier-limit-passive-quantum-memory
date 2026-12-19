import Barrier.GridMass
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
open TwoD TwoD.B
namespace Barrier.Grid
open Shell Shell.Plane Propagation
set_option linter.unusedSectionVars false
variable {μ : Micro} {L n h w r : ℕ} {periodic : Bool} {x y : Fin L} {i j : Fin n}
  {p q : Point μ L} {V U : Set (Point μ L)} {c b : Bool}

namespace Layout
open Schatten
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S} {H : Interaction d}
  {loc : S → Point μ L} {R : Finset S} {z : S}
variable {G : Layout μ L h w}

theorem diameter (hp : p ∈ V) (hq : q ∈ V) (hs : PieceShape μ L w (2+h) V)
    (periodic : Bool) (k : Fin μ.D) : distAxis periodic (p k) (q k) ≤ 4*(2+h) := by
  cases hs with
  | shell a b n ho hb hn =>
    have hr : n ≤ 4*(2+h) := by exact_mod_cast hn
    have ha := hp.1 k
    have hd := hq.1 k
    have := hb k
    exact Thermal.Band.distAxis_le (by omega) (by omega)
  | panel a b n ho hb hn _ =>
    have hr : n ≤ 4*(2+h) := by exact_mod_cast hn
    have ha := hp k
    have hd := hq k
    have := hb k
    exact Thermal.Band.distAxis_le (by omega) (by omega)
  | slab i x y ho hb hn =>
    have hr : L ≤ 4*(2+h) := by exact_mod_cast hn
    exact Thermal.Band.distAxis_le (by omega) (by omega)

def largest (μ : Micro) (h : ℕ) := Shell.size μ (siteVolume μ (5*(2+h)))

theorem upper (hs : 300*w ≤ h) (hh : Physical μ L periodic loc H R) (a : G.Block) :
    weight periodic loc R a ≤ largest μ h := by
  obtain ⟨p,hp⟩ := a.property.2
  have hc : (buffer periodic loc R a).card ≤ siteVolume μ (5*(2+h)) := by
    apply site_count hh.bounds _ p
    intro z hz k
    obtain ⟨x,hx,hg⟩ := mem_region.mp (Finset.mem_inter.mp hz).1
    have hl : distAxis periodic (loc x k) (loc z k) ≤ 10*w := by exact_mod_cast hg k
    have ht := diameter hp (Finset.mem_filter.mp hx).2 (valid a) periodic k
    exact (axis_tri periodic _ (loc x k) _).trans ((Nat.add_le_add ht hl).trans (by omega))
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (Nat.cast_nonneg _))

end Layout

end Barrier.Grid


