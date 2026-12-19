import Barrier.GridPanel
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

theorem out_of_room (hp : p ∈ panel w k a) (hq : q ∈ room w (100*w) d)
    (hc : Close (20*w) p q) : False := by
  have hx := hp.1
  have hy := hq k
  have he := endpoint L (d k)
  have h₁ := hx.1.1
  have h₂ := hx.1.2
  have h₃ := hx.2
  have hd := hc k
  simp [distAxis,cycleDist] at hd
  rcases lt_trichotomy (a k) (d k) with h|h|h
  · have hm := earlier (L := L) h
    omega
  · rw [h] at h₃
    omega
  · have hm := earlier (L := L) h
    omega

theorem separated (hp : p ∈ panel w k a) (hq : q ∈ shell w s d)
    (he : colour s = false) (hc : Close (20*w) p q) : False := by
  have hs : 0 < s := by
    simp [colour] at he
    omega
  exact out_of_room hp (room_mono (Nat.le_mul_of_pos_left _ hs) hq.1) hc

theorem different (hp : p ∈ panel w k a) (hq : p ∈ shell w s d) : False := by
  have hl := hq.1 k
  have he : a k = d k :=
    unique hp.1.1 (by unfold cell; omega)
  have ht := hp.1.2
  rw [he] at ht
  omega

def bottom (L w : ℕ) (k : Fin μ.D) (a : Fin μ.D → Fin n) (i : Fin μ.D) :=
  if i = k then lo L (a i) else lo L (a i) + 200*w

def top (L w : ℕ) (k : Fin μ.D) (a : Fin μ.D → Fin n) (i : Fin μ.D) :=
  if i = k then lo L (a i) + 100*w else hi L (a i) - 100*w

theorem panel_iff (hl : 300*w ≤ L/n) :
    p ∈ panel w k a ↔ ∀ m, bottom L w k a m ≤ (p m).val ∧ (p m).val < top L w k a m := by
  have hh := (widths L (a k)).1
  constructor
  · intro hp m
    by_cases he : m = k
    · subst m
      simpa [bottom,top] using And.intro hp.1.1.1 hp.1.2
    · have hm := hp.2 m he
      unfold middle at hm
      simp only [bottom,top,ite_eq_right he]
      omega
  · intro hp
    constructor
    · have hg := hp k
      simp only [bottom,top,ite_true] at hg
      exact ⟨⟨hg.1,by omega⟩,hg.2⟩
    · intro m he
      have hm := hp m
      simp only [bottom,top,ite_eq_right he] at hm
      unfold middle
      omega

end Barrier.Grid


