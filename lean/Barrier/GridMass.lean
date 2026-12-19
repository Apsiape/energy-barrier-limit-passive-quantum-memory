import Barrier.GridAverage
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

theorem sites_count (hh : Physical μ L periodic loc H R) :
    R.card ≤ L^μ.D * μ.occupancy := by
  let f (p : Point μ L) := Finset.univ.filter fun z => loc z = p
  have hs : R ⊆ Finset.univ.biUnion f := fun z _ => Finset.mem_biUnion.mpr
    ⟨loc z,Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩
  refine (Finset.card_le_card hs).trans ((Finset.card_biUnion_le_card_mul _ f μ.occupancy
    (fun p _ => hh.bounds.1 p)).trans ?_)
  simp [Point]

theorem color_count (G : Layout μ L h w) (periodic : Bool) (loc : S → Point μ L)
    (R : Finset S) (b : Bool) :
    ∑ a : G.Block with side a = b, (buffer periodic loc R a).card ≤ R.card := by
  let U := Finset.univ.filter fun a : G.Block => side a = b
  have hd : (U : Set G.Block).PairwiseDisjoint (buffer periodic loc R) := by
    intro a ha a' ha' he
    exact buffer_disjoint _ _ _ ((Finset.mem_filter.mp ha).2.trans
      (Finset.mem_filter.mp ha').2.symm) he
  rw [← Finset.card_biUnion hd]
  exact Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ => zone_sub)

theorem buffer_count (G : Layout μ L h w) (periodic : Bool) (loc : S → Point μ L)
    (R : Finset S) :
    ∑ a : G.Block, (buffer periodic loc R a).card ≤ 2 * R.card := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a => side a = true),
    two_mul]
  refine Nat.add_le_add (G.color_count _ _ _ true) ?_
  simpa only [Bool.not_eq_true] using G.color_count periodic loc R false

def weight (periodic : Bool) (loc : S → Point μ L) (R : Finset S) (a : G.Block) :=
  Shell.size μ (buffer periodic loc R a).card

def weightFactor (μ : Micro) : ℝ := 1 + 2*(μ.occupancy:ℝ)*μ.dim

theorem mass (G : Layout μ L h w) (hh : Physical μ L periodic loc H R) :
    ∑ a : G.Block, weight periodic loc R a ≤ (L:ℝ)^μ.D * weightFactor μ := by
  have hb := (G.buffer_count periodic loc R).trans
    (Nat.mul_le_mul_left _ (sites_count hh))
  have hc : (∑ a : G.Block, ((buffer periodic loc R a).card:ℝ)) ≤
      2*((L:ℝ)^μ.D * μ.occupancy) := by exact_mod_cast hb
  have hu : (Fintype.card G.Block:ℝ) ≤ (L:ℝ)^μ.D := by exact_mod_cast G.count_blocks
  simp only [weight,Shell.size,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,mul_one,← Finset.sum_mul]
  apply (add_le_add hu (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _))).trans_eq
  unfold weightFactor
  ring

end Layout

end Barrier.Grid


