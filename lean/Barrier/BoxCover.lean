import Barrier.BoxLevel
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

def planarLayout (μ : Micro) : Layout where
  N := 8*(4*(2*⌊μ.r⌋₊+1)+4*(2*⌊μ.r⌋₊+1))
  w := 0
  M := μ.occupancy*μ.z
  e := ⌊μ.r⌋₊
  J := (uniformBounds μ).J₀
  nonneg := zero_le_one.trans (uniformBounds μ).hJ

theorem box_cover (periodic : Bool) (loc : S → Point μ L) (R : Finset S)
    (i : Bool) (a b : Fin L) (s t : ℕ) (hg : Scale μ g) :
    Cover (planarLayout μ) periodic loc R (boxLevel periodic loc i a b s t) g
      (boxLines i a b s t g ⌊μ.r⌋₊) := by
  refine ⟨?_,boxLines_card _ _ _ _ _ _ _,le_rfl,le_rfl,le_rfl⟩
  intro z hz
  obtain ⟨_,k,hk,hz⟩ := Finset.mem_filter.mp hz
  have hr : ⌊μ.r⌋₊ ≤ k := by have := hg.large; have := levels_bound hk; omega
  unfold boxLevel at hz
  rcases max_choice (distAxis periodic a (loc z (fixed μ i)) - s)
    (distAxis periodic b (loc z (fixed μ (!i))) - t) with hl|hl
  · rw [hl] at hz
    refine ⟨(i,loc z (fixed μ i)),Finset.mem_biUnion.mpr
      ⟨k,hk,Finset.mem_union_left _ (axisWindow_mem i hr hz)⟩,?_⟩
    simp [distAxis,cycleDist]
  · rw [hl] at hz
    refine ⟨(!i,loc z (fixed μ (!i))),Finset.mem_biUnion.mpr
      ⟨k,hk,Finset.mem_union_right _ (axisWindow_mem _ hr hz)⟩,?_⟩
    simp [distAxis,cycleDist]

theorem box_rim (periodic : Bool) (loc : S → Point μ L) (R : Finset S)
    (i : Bool) (a b : Fin L) (s t : ℕ) (hg : Scale μ g) (hw : 204*g ≤ w) :
    rim R (boxLevel periodic loc i a b s t) g ⌊μ.r⌋₊ ⊆
      box periodic loc R i a b (s+2*w) (t+2*w) := by
  rw [← below_box]
  intro z hz
  obtain ⟨hr,k,hk,_,hu⟩ := Finset.mem_filter.mp hz
  have := levels_bound hk
  have := hg.large
  exact mem_below.mpr ⟨hr,by omega⟩

end Barrier.Thermal.Band


