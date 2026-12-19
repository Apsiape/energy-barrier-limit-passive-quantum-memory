import Barrier.GridBlocks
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

theorem body_disjoint (loc : S → Point μ L) (R : Finset S)
    {a b : G.Block} (he : a ≠ b) : Disjoint (body loc R a) (body loc R b) := by
  rw [Finset.disjoint_left]
  exact fun _ h₁ h₂ => he (match_at (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₂).2)

theorem contains (periodic : Bool) (loc : S → Point μ L) (R : Finset S)
    (a : G.Block) : body loc R a ⊆ buffer periodic loc R a :=
  zone_base (Nat.cast_nonneg _) (Finset.filter_subset _ _)

theorem near (a : G.Block) (hz : z ∈ buffer periodic loc R a) :
    ∃ p ∈ area a, Close (10*w) p (loc z) := by
  obtain ⟨u,hu,hg⟩ := mem_region.mp (Finset.mem_inter.mp hz).1
  refine ⟨loc u,(Finset.mem_filter.mp hu).2,fun k => ?_⟩
  have hl : distAxis periodic (loc u k) (loc z k) ≤ 10*w := by exact_mod_cast hg k
  cases periodic
  · exact (min_le_left _ _).trans hl
  · exact hl

theorem buffer_disjoint (periodic : Bool) (loc : S → Point μ L) (R : Finset S)
    {a b : G.Block} (he : side a = side b) (hne : a ≠ b) :
    Disjoint (buffer periodic loc R a) (buffer periodic loc R b) := by
  rw [Finset.disjoint_left]
  intro z ha hb
  obtain ⟨p,hp,h₁⟩ := near a ha
  obtain ⟨q,hq,h₂⟩ := near b hb
  apply hne
  apply match_close he hp hq
  intro k
  exact (axis_tri true _ (loc z k) _).trans ((Nat.add_le_add (h₁ k) (h₂.symm k)).trans
    (by omega))

theorem reserve_count (G : Layout μ L h w) (hh : Physical μ L periodic loc H R) :
    (rest G loc R).card * h^2 ≤
    if h < L then μ.occupancy * (μ.D^2 * (300*w)^2 * L^μ.D) else 0 := by
  let U := (Set.toFinite (remainder G.family)).toFinset
  let f (p : Point μ L) := Finset.univ.filter fun z => loc z = p
  have hs : rest G loc R ⊆ U.biUnion f := by
    intro z hz
    have ht := (Finset.mem_filter.mp hz).2
    exact Finset.mem_biUnion.mpr ⟨loc z,(Set.Finite.mem_toFinset _).mpr ht,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩
  have hm := (Finset.card_le_card hs).trans
    (Finset.card_biUnion_le_card_mul U f μ.occupancy (fun p _ => hh.bounds.1 p))
  have he : U.card = (remainder G.family).ncard := (Set.ncard_eq_toFinset_card _).symm
  rw [he,mul_comm] at hm
  refine (Nat.mul_le_mul_right _ hm).trans ?_
  rw [mul_assoc]
  refine (Nat.mul_le_mul_left _ G.reserve).trans ?_
  split <;> simp

end Layout

end Barrier.Grid


