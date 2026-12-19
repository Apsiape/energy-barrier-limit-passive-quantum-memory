import Barrier.WideFaces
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


theorem OnFace.increase {z : Point μ L} (he : OnFace periodic a b z i s)
    (hu : s ≤ u) : OnFace periodic a b z i u := he.imp (·.trans hu) (·.trans hu)

theorem front_cover (he : ∀ x ∈ P, ∃ i, OnFace periodic a b (loc x) i s)
    (hu : s+47*m ≤ u) :
    P ⊆ joint periodic loc P a b u ∪ Finset.univ.biUnion (face periodic loc P a b s m) := by
  intro x hx
  obtain ⟨i,hi⟩ := he x hx
  by_cases hv : ∀ j, i ≠ j → ¬OnFace periodic a b (loc x) j (s+47*m)
  · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨i,Finset.mem_univ _,Finset.mem_filter.mpr ⟨hx,hi,hv⟩⟩)
  push Not at hv
  obtain ⟨j,hj,hv⟩ := hv
  exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨(i,j),Finset.mem_univ _,
    Finset.mem_filter.mpr ⟨hx,hj,hi.increase (by omega),hv.increase hu⟩⟩)

theorem transverse (i : Fin μ.D) : ∃ j, i ≠ j := by
  have h := μ.high
  by_cases he : i.val = 0
  · exact ⟨⟨1,by omega⟩,by intro h; have := congrArg Fin.val h; simp [he] at this⟩
  exact ⟨⟨0,by omega⟩,fun h => he (congrArg Fin.val h)⟩

end Barrier.Wide


