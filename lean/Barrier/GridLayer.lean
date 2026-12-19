import Barrier.GridRoom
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

theorem shell_shape (hu : L/n+1 ≤ 2*h) (hp : p ∈ shell w s a) :
    PieceShape μ L w (2+h) (shell w s a) := by
  let t := s*(100*w)
  let x : Point μ L := fun k => ⟨lo L (a k)+100*w+t,by
    have hq : lo L (a k)+100*w+t ≤ (p k).val := (hp.1 k).1
    exact hq.trans_lt (p k).isLt⟩
  let y : Point μ L := fun k => ⟨hi L (a k)-t-1,by
    have hq : (p k).val + t < hi L (a k) := (hp.1 k).2
    have he := endpoint L (a k)
    omega⟩
  have he : (shell w s a : Set (Point μ L)) = layer x y (100*w) := by
    ext q
    simp only [shell,room,layer,rect,Set.mem_sdiff,mem_ofPred_eq,x,y,t]
    have hv (k : Fin μ.D) := (hp.1 k).2
    refine and_congr ?_ ?_
    · apply forall_congr'
      intro k
      have := hv k
      omega
    · rw [not_forall]
      apply exists_congr
      intro k
      have := hv k
      omega
  rw [he]
  refine .shell _ _ (2*h) ?_ ?_ ?_
  · intro k
    have hv := hp.1 k
    simp only [x,y,t]
    omega
  · intro k
    have hb := (widths L (a k)).2
    simp only [x,y,t]
    omega
  · push_cast
    linarith [Nat.cast_nonneg (α := ℝ) h]

theorem same_shell (hw : 0 < w)
    (hp : p ∈ shell w s a) (hq : q ∈ shell w t d) (hc : Close r p q)
    (hg : r = 0 ∨ (r = 20*w ∧ colour s = colour t)) : a = d ∧ s = t := by
  have ha := same_room hw hp.1 hq.1 (hc.mono (by rcases hg with h|h <;> omega))
  subst d
  exact ⟨rfl,shell_index hw hp hq hc hg⟩

end Barrier.Grid


