import Barrier.Strip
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

variable {l n : ℕ}

def center (hl : l+n < L) (j : Bool) : Fin L :=
  if j then ⟨l+n/4,by omega⟩ else ⟨l+3*(n/4),by omega⟩

theorem center_inside (hl : l+n < L) (hn : 8*w ≤ n) (j : Bool) :
    let b := center hl j
    let t := (n/4-2*w)+w
    l+t ≤ b.val ∧ b.val+t ≤ l+n := by
  cases j <;> simp [center] <;> omega

theorem split_disjoint (hl : l+n < L) (hn : 8*w ≤ n) (hw : 0 < w)
    (j k : Bool) (hjk : j ≠ k) :
    Disjoint
      (box periodic loc R i a (center hl j) s ((n/4-2*w)+w))
      (box periodic loc R i a (center hl k) s ((n/4-2*w)+w)) := by
  have hb := center_inside hl hn j
  have hc := center_inside hl hn k
  dsimp only at hb hc
  apply Finset.disjoint_left.mpr
  intro z hz hz'
  have h₁ := (distAxis_iff (by omega : n/4-2*w+w ≤ (center hl j).val)
    (by omega)).mp (mem_box.mp hz).2.2
  have h₂ := (distAxis_iff (by omega : n/4-2*w+w ≤ (center hl k).val)
    (by omega)).mp (mem_box.mp hz').2.2
  cases j <;> cases k <;> simp [center] at hjk h₁ h₂ <;> omega

def trimmings (periodic : Bool) (loc : S → Point μ L) (R : Finset S)
    (i : Bool) (a : Fin L) (s w : ℕ) (hl : l+n < L) :=
  box periodic loc R i a ⟨l,by omega⟩ s (8*w) ∪
    box periodic loc R i a ⟨l+2*(n/4),by omega⟩ s (8*w) ∪
    box periodic loc R i a ⟨l+n,hl⟩ s (8*w)

theorem trim_cover (hl : l+n < L) (hw : 0 < w) :
    strip periodic loc R i a s l n ⊆ trimmings periodic loc R i a s w hl ∪
      Finset.univ.biUnion (fun j => box periodic loc R i a (center hl j) s (n/4-2*w)) := by
  intro z hz
  obtain ⟨hr,hs,h₁,h₂⟩ := mem_strip.mp hz
  let y := (loc z (fixed μ (!i))).val
  change l ≤ y at h₁
  change y ≤ l+n at h₂
  by_cases ht : y ≤ l+2*w
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (mem_box.mpr ⟨hr,hs,distAxis_le (by change l ≤ y+8*w; omega)
        (by change y ≤ l+8*w; omega)⟩)))
  by_cases ht' : y+2*w ≤ l+2*(n/4)
  · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨true,Finset.mem_univ _,
      mem_box.mpr ⟨hr,hs,distAxis_le (by change l+n/4 ≤ y+(n/4-2*w); omega)
        (by change y ≤ l+n/4+(n/4-2*w); omega)⟩⟩)
  by_cases ht'' : y ≤ l+2*(n/4)+2*w
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (mem_box.mpr ⟨hr,hs,distAxis_le (by change l+2*(n/4) ≤ y+8*w; omega)
        (by change y ≤ l+2*(n/4)+8*w; omega)⟩)))
  by_cases ht₃ : y+2*w ≤ l+4*(n/4)
  · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨false,Finset.mem_univ _,
      mem_box.mpr ⟨hr,hs,distAxis_le (by change l+3*(n/4) ≤ y+(n/4-2*w); omega)
        (by change y ≤ l+3*(n/4)+(n/4-2*w); omega)⟩⟩)
  exact Finset.mem_union_left _ (Finset.mem_union_right _
    (mem_box.mpr ⟨hr,hs,distAxis_le (by change l+n ≤ y+8*w; omega)
      (by change y ≤ l+n+8*w; omega)⟩))

end Barrier.Thermal.Band


