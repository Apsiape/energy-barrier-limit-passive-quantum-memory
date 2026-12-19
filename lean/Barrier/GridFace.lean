import Barrier.GridWall
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
open TwoD TwoD.B
namespace Barrier.Grid
open Shell Shell.Plane Propagation
set_option linter.unusedSectionVars false
variable {μ : Micro} {L n h w r : ℕ} {periodic : Bool} {x y : Fin L} {i j : Fin n}
  {p q : Point μ L} {V U : Set (Point μ L)} {c b : Bool}

variable {a d : Fin μ.D → Fin n} {s t : ℕ} {k l : Fin μ.D}

theorem panel_shape (hl : 300*w ≤ L/n) (hu : L/n+1 ≤ 2*h) (hp : p ∈ panel w k a) :
    PieceShape μ L w (2+h) (panel w k a) := by
  have hb := (panel_iff hl).mp hp
  have ht (m) : top L w k a m ≤ hi L (a m) ∧ lo L (a m) ≤ bottom L w k a m := by
    have hg := (widths L (a m)).1
    unfold top bottom
    split <;> omega
  let x : Point μ L := fun m => ⟨bottom L w k a m,(hb m).1.trans_lt (p m).isLt⟩
  let y : Point μ L := fun m => ⟨top L w k a m-1,by
    have hq := hb m
    have he := (ht m).1.trans (endpoint L (a m))
    omega⟩
  have he : (panel w k a : Set (Point μ L)) = rect x y := by
    ext q
    rw [panel_iff hl]
    apply forall_congr'
    intro m
    have := hb m
    simp only [x,y]
    omega
  rw [he]
  refine .panel _ _ (2*h) ?_ ?_ ?_ ⟨k,?_⟩
  · intro m
    have := hb m
    simp only [x,y]
    omega
  · intro m
    have := ht m
    have := (widths L (a m)).2
    simp only [x,y]
    omega
  · push_cast
    linarith [Nat.cast_nonneg (α := ℝ) h]
  · have hg := hb k
    simp [x,y,top,bottom] at hg ⊢
    omega

end Barrier.Grid


