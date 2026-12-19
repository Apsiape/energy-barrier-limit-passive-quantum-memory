import Barrier.BoxRemoval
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

/-- The long coordinate is in a lift inside [0,L), with both endpoints included.
The short coordinate is a metric ball and can freely wrap across a seam. -/
def strip (periodic : Bool) (loc : S → Point μ L) (R : Finset S)
    (i : Bool) (a : Fin L) (s l n : ℕ) :=
  R.filter fun z => distAxis periodic a (loc z (fixed μ i)) ≤ s ∧
    l ≤ (loc z (fixed μ (!i))).val ∧ (loc z (fixed μ (!i))).val ≤ l+n

theorem mem_strip {z : S} :
    z ∈ strip periodic loc R i a s l n ↔ z ∈ R ∧
      distAxis periodic a (loc z (fixed μ i)) ≤ s ∧
      l ≤ (loc z (fixed μ (!i))).val ∧ (loc z (fixed μ (!i))).val ≤ l+n :=
  Finset.mem_filter

theorem strip_mono {l' n' : ℕ} (hs : s ≤ u) (hl : l ≤ l') (hn : l'+n' ≤ l+n) :
    strip periodic loc R i a s l' n' ⊆ strip periodic loc R i a u l n := by
  intro z hz
  rw [mem_strip] at hz ⊢
  exact ⟨hz.1,hz.2.1.trans hs,hl.trans hz.2.2.1,hz.2.2.2.trans hn⟩

theorem distAxis_le (hl : x.val ≤ y.val+r) (hr : y.val ≤ x.val+r) :
    distAxis periodic x y ≤ r := by
  cases periodic <;> simp [distAxis,cycleDist] <;> omega

theorem distAxis_iff (hl : r ≤ x.val) (hr : x.val+r < L) :
    distAxis periodic x y ≤ r ↔ x.val ≤ y.val+r ∧ y.val ≤ x.val+r := by
  cases periodic <;> simp [distAxis,cycleDist] <;> omega

theorem box_strip (hl : t ≤ b.val) (hr : b.val+t < L) :
    box periodic loc R i a b s t = strip periodic loc R i a s (b.val-t) (2*t) := by
  ext z
  rw [mem_box,mem_strip,distAxis_iff hl hr]
  exact and_congr_right fun _ => and_congr_right fun _ => by omega

theorem strip_box (hn : l+n < L) :
    strip periodic loc R i a s l n ⊆ box periodic loc R i a ⟨l,by omega⟩ s n := by
  intro z hz
  obtain ⟨h₁,h₂,h₃,h₄⟩ := mem_strip.mp hz
  exact mem_box.mpr ⟨h₁,h₂,distAxis_le (by simp; omega) h₄⟩

end Barrier.Thermal.Band


