import Barrier.GridShort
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

def room (w t : ℕ) (a : Fin μ.D → Fin n) : Set (Point μ L) :=
  {p | ∀ k, lo L (a k) + 100*w + t ≤ (p k).val ∧ (p k).val + t < hi L (a k)}

def shell (w s : ℕ) (a : Fin μ.D → Fin n) : Set (Point μ L) :=
  room w (s*(100*w)) a \ room w (s*(100*w)+100*w) a

theorem shell_cover (hw : 0 < w) (hp : p ∈ room w 0 a) :
    ∃ s, p ∈ shell w s a := by
  have h : ∃ s, p ∉ room w (s*(100*w)+100*w) a := by
    refine ⟨L,fun hg => ?_⟩
    have hi := (hg (axis μ)).1
    have hm : L ≤ L*(100*w) := Nat.le_mul_of_pos_right L (by omega)
    omega
  let s := Nat.find h
  refine ⟨s,?_,Nat.find_spec h⟩
  by_cases he : s = 0
  · simpa [he] using hp
  have hf := not_not.mp (Nat.find_min h (show s-1 < s by omega))
  rwa [← Nat.succ_mul,show (s-1).succ = s by omega] at hf

theorem room_order (_hw : 0 < w) (hij : i < j)
    (hx : lo L i + 100*w ≤ x.val ∧ x.val < hi L i)
    (hy : lo L j + 100*w ≤ y.val ∧ y.val < hi L j) :
    20*w < distAxis true x y := by
  have hm := earlier (L := L) hij
  simp [distAxis,cycleDist]
  omega

theorem same_interval (hw : 0 < w)
    (hx : lo L i + 100*w ≤ x.val ∧ x.val < hi L i)
    (hy : lo L j + 100*w ≤ y.val ∧ y.val < hi L j)
    (hc : distAxis true x y ≤ 20*w) : i = j := by
  rcases lt_trichotomy i j with h|h|h
  · exact False.elim (not_le_of_gt (room_order hw h hx hy) hc)
  · exact h
  · have hd : distAxis true y x ≤ 20*w := by
      simp only [distAxis,cycleDist] at hc ⊢
      rwa [add_comm]
    exact False.elim (not_le_of_gt (room_order hw h hy hx) hd)

theorem same_room (hw : 0 < w) (hp : p ∈ room w s a) (hq : q ∈ room w t d)
    (hc : Close (20*w) p q) : a = d := by
  funext k
  have h₁ := hp k
  have h₂ := hq k
  exact same_interval hw (by omega) (by omega) (hc k)

theorem room_mono (h : s ≤ t) (hq : p ∈ room w t a) : p ∈ room w s a := by
  intro k
  have hg := hq k
  omega

theorem inside (h : s+r ≤ t) (hq : q ∈ room w t a)
    (hc : Close r p q) : p ∈ room w s a := by
  intro k
  have hg := hq k
  have he := endpoint L (a k)
  have hd := Thermal.Band.distAxis_iff (periodic := true) (y := p k) (x := q k) (r := r) (by omega) (by omega)
  have hb := hd.mp (hc.symm k)
  omega

theorem shell_index (_hw : 0 < w)
    (hp : p ∈ shell w s a) (hq : q ∈ shell w t a) (hc : Close r p q)
    (hg : r = 0 ∨ (r = 20*w ∧ colour s = colour t)) : s = t := by
  have hgap (u v : ℕ) (hu : u < v) (hf : r = 0 ∨ (r = 20*w ∧ colour u = colour v)) :
      u*(100*w)+100*w+r ≤ v*(100*w) := by
    rcases hf with rfl|⟨rfl,he⟩
    · simpa [Nat.succ_mul] using Nat.mul_le_mul_right (100*w) (show u.succ ≤ v from hu)
    · have ht := Nat.mul_le_mul_right (100*w) (even_gap he hu)
      rw [Nat.add_mul] at ht
      omega
  rcases lt_trichotomy s t with h|h|h
  · exact False.elim (hp.2 (inside (hgap _ _ h hg) hq.1 hc))
  · exact h
  · exact False.elim (hq.2 (inside (hgap _ _ h (hg.imp_right fun h' => ⟨h'.1,h'.2.symm⟩)) hp.1 hc.symm))

end Barrier.Grid


