import Barrier.GridSkin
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

def pair (L n w : ℕ) (k l : Fin μ.D) : Finset (Point μ L) :=
  if k = l then ∅ else Fintype.piFinset fun m =>
    if m ∈ ({k,l} : Finset (Fin μ.D)) then bands L n w else Finset.univ

theorem pair_count (L n w : ℕ) (k l : Fin μ.D) :
    (pair L n w k l).card ≤ (n*(300*w))^2 * L^(μ.D-2) := by
  unfold pair
  split
  · simp
  next he =>
    let D : Finset (Fin μ.D) := {k,l}
    have hd : D.card = 2 := by simp [D,he]
    let f (m : Fin μ.D) := if m ∈ D then bands L n w else Finset.univ
    rw [Fintype.card_piFinset,← Finset.prod_mul_prod_compl D]
    have hb : (∏ m ∈ D, (f m).card) = (bands L n w).card^2 := by
      refine (Finset.prod_congr rfl (g := fun _ => (bands L n w).card)
        (fun m hm => by simp [f,hm])).trans ?_
      rw [Finset.prod_const,hd]
    have hr : (∏ m ∈ Dᶜ, (f m).card) = L^(μ.D-2) := by
      refine (Finset.prod_congr rfl (g := fun _ => L)
        (fun m hm => by simp [f,Finset.mem_compl.mp hm])).trans ?_
      rw [Finset.prod_const,Finset.card_compl,hd,Fintype.card_fin]
    change (∏ m ∈ D, (f m).card) * (∏ m ∈ Dᶜ, (f m).card) ≤ _
    rw [hb,hr]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (bands_bound _ _ _) _)

theorem count (μ : Micro) (hn : 0 < n) (hw : 0 < w) :
    (remainder (pieces μ L n w)).ncard ≤ μ.D^2 * ((n*(300*w))^2 * L^(μ.D-2)) := by
  let f (u : Fin μ.D × Fin μ.D) := pair L n w u.1 u.2
  have hs : remainder (pieces μ L n w) ⊆ ↑(Finset.univ.biUnion f) := by
    intro p hp
    obtain ⟨k,l,he,hk,hl⟩ := reserve_pair hn hw hp
    refine Finset.mem_biUnion.mpr ⟨(k,l),Finset.mem_univ _,?_⟩
    change p ∈ pair L n w k l
    rw [pair,ite_eq_right he,Fintype.mem_piFinset]
    intro m
    split
    next hm =>
      simp only [Finset.mem_insert,Finset.mem_singleton] at hm
      rcases hm with rfl|rfl <;> assumption
    exact Finset.mem_univ _
  refine (Set.ncard_le_ncard hs).trans ?_
  rw [Set.ncard_coe_finset]
  refine (Finset.card_biUnion_le_card_mul _ f _ (fun _ _ => pair_count _ _ _ _ _)).trans ?_
  simp [sq]

end Barrier.Grid


