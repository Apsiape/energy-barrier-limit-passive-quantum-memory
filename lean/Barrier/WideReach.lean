import Barrier.WideShape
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


open Shell Shell.Plane Thermal.Band.PlanarScale
variable {V : Set (Point μ L)} {c H : ℝ}

theorem tests_box (he : Encloses periodic V a b n s) (hr : r ≤ n) :
    Box periodic loc (tests periodic loc R V r) a (2*n) := by
  intro x hx
  obtain ⟨_,y,hy,ht⟩ := Finset.mem_filter.mp hx
  exact (he y hy).1.trans (show Near periodic y (loc x) r from ht) (by omega)

theorem tests_outer (he : Encloses periodic V a b n s) (hr : r+t ≤ n) :
    Box periodic loc (pad periodic loc R (tests periodic loc R V r) t) a (2*n) := by
  intro x hx
  obtain ⟨_,y,hy,ht⟩ := mem_pad.mp hx
  obtain ⟨_,z,hz,hz'⟩ := Finset.mem_filter.mp hy
  have ha : Near periodic z (loc y) r := hz'
  exact (he z hz).1.trans (ha.trans ht hr) (by omega)

theorem pad_tests (hu : r+t ≤ u) :
    pad periodic loc R (pad periodic loc R (occupied loc R V) r) t ⊆
      tests periodic loc R V u := by
  intro x hx
  obtain ⟨hr,y,hy,ht⟩ := mem_pad.mp hx
  obtain ⟨_,z,hz,he⟩ := mem_pad.mp hy
  exact Finset.mem_filter.mpr ⟨hr,loc z,(Finset.mem_filter.mp hz).2,he.trans ht hu⟩

theorem face_pad (he : Encloses periodic V a b n s)
    (hx : x ∈ pad periodic loc R (occupied loc R V) r) :
    ∃ i, OnFace periodic a b (loc x) i (s+r) := by
  obtain ⟨_,y,hy,ht⟩ := mem_pad.mp hx
  obtain ⟨i,hi⟩ := (he _ (Finset.mem_filter.mp hy).2).2
  exact ⟨i,hi.move ht le_rfl⟩

theorem zone_test (hi : k*w ≤ u) :
    zone periodic loc R (occupied loc R V) (w:ℝ) k ⊆ tests periodic loc R V u := by
  rw [zone_pad]
  intro x hx
  obtain ⟨hr,y,hy,ht⟩ := mem_pad.mp hx
  exact Finset.mem_filter.mpr ⟨hr,loc y,(Finset.mem_filter.mp hy).2,fun i => (ht i).trans hi⟩

end Barrier.Wide


