import Barrier.GridLayer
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

def mark (w : ℕ) (i : Fin n) (x : Fin L) :=
  cell i x ∧ x.val < lo L i + 100*w

def middle (w : ℕ) (i : Fin n) (x : Fin L) :=
  lo L i + 200*w ≤ x.val ∧ x.val + 100*w < hi L i

def panel (w : ℕ) (k : Fin μ.D) (a : Fin μ.D → Fin n) : Set (Point μ L) :=
  {p | mark w (a k) (p k) ∧ ∀ l, l ≠ k → middle w (a l) (p l)}

theorem middle_cell (g : middle w i x) : cell i x := by
  unfold cell
  unfold middle at g
  omega

theorem clear (hl : 300*w ≤ L/n) (hx : mark w i x) (hy : middle w j y) :
    20*w < distAxis true x y := by
  have hh := endpoint L j
  have hx₀ := hx.1.1
  have hx₁ := hx.2
  unfold middle at hy
  simp [distAxis,cycleDist]
  rcases lt_trichotomy i j with h|rfl|h
  · have hf := earlier (L := L) h
    have hg := (widths L i).1
    omega
  · omega
  · have hf := earlier (L := L) h
    omega

theorem mark_order (hl : 300*w ≤ L/n) (hij : i < j)
    (hx : mark w i x) (hy : mark w j y) : 20*w < distAxis true x y := by
  have ht := earlier (L := L) hij
  have he := endpoint L j
  have hi := (widths L i).1
  have hj := (widths L j).1
  have hx₀ := hx.1.1
  have hy₀ := hy.1.1
  have hx₁ := hx.2
  have hy₁ := hy.2
  simp [distAxis,cycleDist]
  omega

theorem same_panel (hw : 0 < w) (hl : 300*w ≤ L/n)
    (hp : p ∈ panel w k a) (hq : q ∈ panel w l d)
    (hc : Close (20*w) p q) : k = l ∧ a = d := by
  have he : k = l := by
    by_contra hh
    exact not_le_of_gt (clear hl hp.1 (hq.2 _ hh)) (hc k)
  subst l
  refine ⟨rfl,?_⟩
  funext m
  by_cases hm : m = k
  · subst m
    rcases lt_trichotomy (a k) (d k) with h|h|h
    · exact False.elim (not_le_of_gt (mark_order hl h hp.1 hq.1) (hc k))
    · exact h
    · exact False.elim (not_le_of_gt (mark_order hl h hq.1 hp.1) (hc.symm k))
  · have h₁ := hp.2 m hm
    have h₂ := hq.2 m hm
    unfold middle at h₁ h₂
    exact same_interval hw (by omega) (by omega) (hc m)

end Barrier.Grid


