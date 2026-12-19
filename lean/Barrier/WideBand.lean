import Barrier.WidePair
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
open TwoD TwoD.B
namespace Barrier.Wide
open Thermal Thermal.Band Propagation
open Planar Schatten Visible
set_option linter.unusedSectionVars false
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S} {h : Interaction d}
variable {μ : Micro} {L : ℕ} {periodic : Bool} {loc : S → Point μ L}
variable {R P U : Finset S} {i j : Fin μ.D} {a b : Point μ L} {x y : S} {M N : Finset S} {r s t u k g w m n l : ℕ} {p : ℝ}


def OnFace (periodic : Bool) (a b z : Point μ L) (i : Fin μ.D) (s : ℕ) :=
  distAxis periodic (a i) (z i) ≤ s ∨ distAxis periodic (b i) (z i) ≤ s

theorem OnFace.move {z v : Point μ L} (he : OnFace periodic a b z i s)
    (hv : Near periodic z v r) (hu : s+r ≤ u) : OnFace periodic a b v i u :=
  he.imp (fun h => (axis_tri _ _ _ _).trans ((Nat.add_le_add h (hv i)).trans hu))
    (fun h => (axis_tri _ _ _ _).trans ((Nat.add_le_add h (hv i)).trans hu))

def edges (periodic : Bool) (a b : Point μ L) (i : Fin μ.D) (s : ℕ) :=
  coordBall periodic (a i) s ∪ coordBall periodic (b i) s

theorem OnFace.mem {z : Point μ L} (he : OnFace periodic a b z i s) (hs : s ≤ u) :
    z i ∈ edges periodic a b i u :=
  Finset.mem_union.mpr (he.imp
    (fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.trans hs⟩)
    (fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.trans hs⟩))

theorem edges_count (periodic : Bool) (a b : Point μ L) (i : Fin μ.D) (s : ℕ) :
    (edges periodic a b i s).card ≤ 8*(s+1) := by
  apply (Finset.card_union_le _ _).trans
  apply (Nat.add_le_add (coordBall_card _ _ _) (coordBall_card _ _ _)).trans
  omega

def charge (μ : Micro) (n u : ℕ) := loadPair μ n (8*(u+1)) (8*(u+1))

def band (x : Fin L) (r s : ℕ) :=
  Finset.univ.image fun v : (Bool × Bool) × Fin (s+1) => offsetSite x (r+v.2.val) v.1

theorem band_count (x : Fin L) (r : ℕ) (hs : s ≤ 2*u+1) :
    (band x r s).card ≤ 8*(u+1) := by
  apply Finset.card_image_le.trans
  simp
  omega

theorem mem_band {x y : Fin L} (hl : r ≤ distAxis periodic x y)
    (hu : distAxis periodic x y ≤ r+s) : y ∈ band x r s := by
  obtain ⟨v,hv⟩ := site_offset periodic x y
  refine Finset.mem_image.mpr ⟨(v,⟨distAxis periodic x y-r,by omega⟩),Finset.mem_univ _,?_⟩
  simpa only [Nat.add_sub_of_le hl] using hv

end Barrier.Wide


