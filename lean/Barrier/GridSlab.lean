import Barrier.GridLayout
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
open TwoD TwoD.B
namespace Barrier.Grid
open Shell Shell.Plane Propagation
set_option linter.unusedSectionVars false
variable {μ : Micro} {L n h w r : ℕ} {periodic : Bool} {x y : Fin L} {i j : Fin n}
  {p q : Point μ L} {V U : Set (Point μ L)} {c b : Bool}

theorem skipped (h₀ : 100*w ≤ L/n) (hij : i.val+2 ≤ j.val) :
    hi L i + 100*w ≤ lo L j := by
  let k : Fin n := ⟨i.val+1,by omega⟩
  exact (Nat.add_le_add_left h₀ _).trans
    ((widths L k).1.trans (earlier (show k < j from hij)))

theorem slab_order (_hw : 0 < w) (h₀ : 100*w ≤ L/n) (hn : n%2 = 0)
    (hij : i < j) (he : colour i.val = colour j.val)
    (hx : cell i x) (hy : cell j y) : 20*w < distAxis true x y := by
  have hh := skipped h₀ (even_gap he hij)
  have hw' : 100*w ≤ x.val ∨ y.val + 100*w < L := by
    by_cases hi : 0 < i.val
    · left
      let k : Fin n := ⟨0,by omega⟩
      have hf := (widths L k).1.trans ((earlier (show k < i from hi)).trans hx.1)
      omega
    · right
      simp [colour] at he
      let k : Fin n := ⟨j.val+1,by omega⟩
      have hf := (widths L k).1.trans (endpoint L k)
      have hg : y.val < lo L k := hy.2
      omega
  have hx' := hx.2
  have hy' := hy.1
  simp [distAxis,cycleDist]
  omega

theorem slab_sep (hw : 0 < w) (h₀ : 100*w ≤ L/n) (hn : n%2 = 0)
    (he : colour i.val = colour j.val) (hx : cell i x) (hy : cell j y)
    (hc : distAxis true x y ≤ 20*w) : i = j := by
  rcases lt_trichotomy i j with hij|hij|hij
  · exact False.elim (not_le_of_gt (slab_order hw h₀ hn hij he hx hy) hc)
  · exact hij
  · have hd : distAxis true y x ≤ 20*w := by
      simp only [distAxis,cycleDist] at hc ⊢
      rwa [add_comm]
    exact False.elim (not_le_of_gt (slab_order hw h₀ hn hij he.symm hy hx) hd)

def axis (μ : Micro) : Fin μ.D := ⟨0,by have := μ.high; omega⟩

def slabs (μ : Micro) (L n : ℕ) (c : Bool) : Set (Set (Point μ L)) :=
  {V | ∃ i : Fin n, c = colour i.val ∧ V = {x | cell i (x (axis μ))}}

theorem slab_shape (hh : L ≤ h) (hu : L/n+1 ≤ 200*w ∨ L ≤ 200*w)
    (hv : V ∈ slabs μ L n c) (hne : V.Nonempty) :
    PieceShape μ L w (2+h) V := by
  obtain ⟨i,_,rfl⟩ := hv
  obtain ⟨p,hp⟩ := hne
  obtain ⟨hl,hr⟩ := (show cell i (p (axis μ)) from hp)
  have hs := endpoint L i
  let a : Fin L := ⟨lo L i,by omega⟩
  let b : Fin L := ⟨hi L i-1,by omega⟩
  have he : {x : Point μ L | cell i (x (axis μ))} = stripe (axis μ) a b := by
    ext x
    simp only [mem_ofPred_eq,cell,stripe,a,b]
    omega
  rw [he]
  have ht := (widths L i).2
  exact .slab _ _ _ (by simp [a,b]; omega) (by simp [a,b]; omega)
    (by have : (L:ℝ) ≤ h := by exact_mod_cast hh
        linarith [Nat.cast_nonneg (α := ℝ) h])

end Barrier.Grid


