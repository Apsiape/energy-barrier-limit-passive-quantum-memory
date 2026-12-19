import Barrier.GridSpacing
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

def probe (periodic : Bool) (loc : S → Point μ L) (R : Finset S) (r : ℕ)
    (a : G.Block) := tests periodic loc R (area a) r

def multiplicity (μ : Micro) (r : ℕ) := (4*(r+1))^μ.D

/-- One distinct position in each contributing piece suffices, even with inactive sites. -/
theorem overlap (G : Layout μ L h w) (periodic : Bool) (loc : S → Point μ L)
    (R : Finset S) (r : ℕ) (z : S) :
    (Finset.univ.filter fun a : G.Block => z ∈ probe periodic loc R r a).card ≤ multiplicity μ r := by
  let U := Finset.univ.filter fun a : G.Block => z ∈ probe periodic loc R r a
  have hex (a : U) : ∃ p ∈ area a.val, ∀ k, distAxis periodic (loc z k) (p k) ≤ r := by
    obtain ⟨_,p,hp,hg⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp a.property).2
    exact ⟨p,hp,fun k => (Thermal.Band.axis_symmetric periodic _ _).trans_le (hg k)⟩
  choose p hp hg using hex
  choose f hf using fun (a : U) k => axis_candidate (hg a k)
  have hi : Function.Injective f := by
    intro a b he
    have eq : p a = p b := by
      funext k
      apply Fin.ext
      rw [← hf a k,← hf b k,he]
    apply Subtype.ext
    apply match_at (hp a)
    rw [eq]
    exact hp b
  have hb := Fintype.card_le_of_injective f hi
  change U.card ≤ _
  simpa [multiplicity,Fintype.card_fun,Offsets,← mul_assoc] using hb

theorem total (G : Layout μ L h w) (periodic : Bool) (loc : S → Point μ L)
    (R : Finset S) (r : ℕ) (f : S → ℝ) (hf : ∀ z, 0 ≤ f z) :
    (∑ a : G.Block, ∑ z ∈ probe periodic loc R r a, f z) ≤
      multiplicity μ r * ∑ z ∈ R, f z := by
  have he (a : G.Block) : ∑ z ∈ probe periodic loc R r a, f z =
      ∑ z ∈ R, if z ∈ probe periodic loc R r a then f z else 0 := by
    rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr
      (show probe periodic loc R r a ⊆ R from Finset.filter_subset _ _)]
  simp_rw [he]
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro z _
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (G.overlap periodic loc R r z)) (hf z)

theorem test_total (G : Layout μ L h w) (periodic : Bool) (loc : S → Point μ L)
    (R : Finset S) (r : ℕ) (p : ℝ) (T : Tests d) (K ρ : Alg d) :
    (∑ a : G.Block, testSum p T K ρ (probe periodic loc R r a)) ≤
      multiplicity μ r * testSum p T K ρ R := by
  unfold testSum testSquare
  exact G.total periodic loc R r _ (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

end Layout

end Barrier.Grid


