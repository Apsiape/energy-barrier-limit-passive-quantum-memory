import Barrier.GridPickup
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
open TwoD TwoD.B
namespace Barrier.Grid
open Shell Shell.Plane Propagation
set_option linter.unusedSectionVars false
variable {μ : Micro} {L n h w r : ℕ} {periodic : Bool} {x y : Fin L} {i j : Fin n}
  {p q : Point μ L} {V U : Set (Point μ L)} {c b : Bool}

namespace Layout
open Schatten
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S} {H : Interaction d}
  {loc : S → Point μ L} {R : Finset S} {z : S}
variable {G : Layout μ L h w}

open Register RingRecord DoubleCut
variable {ρ : Alg d} {C₀ c₀ : ℝ}

open Assembly Assembly.Joined
variable (Q : G.Answers d periodic loc R) (hρ : State ρ) (t : ℝ)

def skipped (G : Layout μ L h w) (loc : S → Point μ L) (R : Finset S) :=
  (left G.red R \ G.blue.biUnion (G.part loc R)) \ G.red.biUnion (G.part loc R)

theorem unused_sub (G : Layout μ L h w) (loc : S → Point μ L) (R : Finset S) :
    G.skipped loc R ⊆ left G.red (rest G loc R) := by
  rintro (x|x) hx
  · obtain ⟨hb,hr⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨ht,hb⟩ := Finset.mem_sdiff.mp hb
    apply left_mem.mpr
    rcases G.cover (loc := loc) (left_mem.mp ht) with h | ⟨a,ha⟩
    · exact h
    have hx : Sum.inl x ∈ G.part loc R a := left_mem.mpr ha
    cases he : side a
    · exact False.elim (hb (Finset.mem_biUnion.mpr
        ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩,hx⟩))
    · exact False.elim (hr (Finset.mem_biUnion.mpr
        ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩,hx⟩))
  exact False.elim (left_out (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx).1).1)

theorem skipped_log (hh : Physical μ L periodic loc H R) :
    Real.log (Fintype.card (Piece (sites d (labels Q)) (G.skipped loc R))) ≤
      (rest G loc R).card * (μ.dim:ℝ) := by
  have hu := G.unused_sub loc R
  refine (piece_log μ.dim ?_).trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr ((Finset.card_le_card hu).trans Finset.card_image_le)) (by positivity))
  rintro (x|x) hx
  · exact hh.dim x (Finset.mem_filter.mp (left_mem.mp (hu hx))).1
  · exact False.elim (left_out (hu hx))

theorem total_cost (Q : G.Answers d periodic loc R) (ρ : Alg d) (t : ℝ) :
    ∑ a ∈ G.red, localSum Q ρ t a + ∑ a ∈ G.blue, localSum Q ρ t a = amount t Q ρ := by
  have hb : G.blue = Finset.univ.filter (fun a : G.Block => ¬ side a = true) := by
    ext a
    simp [blue]
  rw [hb]
  exact Finset.sum_filter_add_sum_filter_not
    (Finset.univ : Finset G.Block) (fun a => side a = true) (localSum Q ρ t)

end Layout

end Barrier.Grid


