import Barrier.WideBand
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


def Strip (periodic : Bool) (loc : S → Point μ L) (P : Finset S) (a b : Point μ L)
    (i : Fin μ.D) (s : ℕ) := ∀ x ∈ P, OnFace periodic a b (loc x) i s

def Segment (periodic : Bool) (loc : S → Point μ L) (P : Finset S) (a : Point μ L)
    (j : Fin μ.D) (r t : ℕ) :=
  ∀ x ∈ P, r ≤ distAxis periodic (a j) (loc x j) ∧ distAxis periodic (a j) (loc x j) ≤ r+t

theorem seam_count (hh : Physical μ L periodic loc h R) (hb : Box periodic loc P a n)
    (hne : i ≠ j) (hf : Strip periodic loc P a b i s)
    (hg : Segment periodic loc P a j r t) (hs : s ≤ u) (ht : t ≤ 2*u+1) :
    P.card ≤ charge μ n u :=
  pair_count hh hb hne _ _ (edges_count periodic a b i u) (band_count (a j) r ht)
    (fun x hx => ⟨(hf x hx).mem hs,mem_band (hg x hx).1 (hg x hx).2⟩)

theorem corner_count (hh : Physical μ L periodic loc h R) (hb : Box periodic loc P a n)
    (hne : i ≠ j) (hf : Strip periodic loc P a b i u) (hg : Strip periodic loc P a b j u) :
    P.card ≤ charge μ n u :=
  pair_count hh hb hne _ _ (edges_count periodic a b i u) (edges_count periodic a b j u)
    (fun x hx => ⟨(hf x hx).mem le_rfl,(hg x hx).mem le_rfl⟩)

theorem Strip.enlarge (hf : Strip periodic loc P a b i s) (hm : M ⊆ P) (R : Finset S) (m : ℕ) :
    Strip periodic loc (pad periodic loc R M m) a b i (s+m) := by
  intro x hx
  obtain ⟨_,y,hy,he⟩ := mem_pad.mp hx
  exact (hf y (hm hy)).move he le_rfl

theorem adjacent (he : Near periodic (loc x) (loc y) m) (a : Point μ L) (j : Fin μ.D) :
    distAxis periodic (a j) (loc y j) ≤ distAxis periodic (a j) (loc x j)+m :=
  (axis_tri _ _ _ _).trans (Nat.add_le_add_left (he j) _)

end Barrier.Wide


