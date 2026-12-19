import Barrier.GridOverlap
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

/-- A direct normalization estimate for a fractional power, including zero total cost. -/
theorem fractional {I : Type} [Fintype I] {g : I → ℝ} {N Y θ : ℝ}
    (hg : ∀ i, 0 ≤ g i) (hc : Fintype.card I ≤ N) (hy : 0 ≤ Y)
    (hs : ∑ i, g i ≤ N*Y) (ht : 0 < θ) (hu : θ ≤ 1) :
    ∑ i, (g i)^θ ≤ 2*N*Y^θ := by
  rcases hy.eq_or_lt with h|h
  · subst Y
    have hz (i) : g i = 0 := by
      have he := (Finset.single_le_sum (f := g) (fun j _ => hg j)
        (Finset.mem_univ i)).trans hs
      exact le_antisymm (by simpa using he) (hg i)
    simp [hz,Real.zero_rpow ht.ne']
  have he (i) : (g i/Y)^θ ≤ 1+g i/Y := by
    have hn := div_nonneg (hg i) h.le
    rcases le_total (g i/Y) 1 with hi|hi
    · exact (Real.rpow_le_one hn hi ht.le).trans (le_add_of_nonneg_right hn)
    · exact (Real.rpow_le_self_of_one_le hi hu).trans (le_add_of_nonneg_left zero_le_one)
  have hm : (∑ i, (g i)^θ) / Y^θ ≤ 2*N := by
    rw [Finset.sum_div]
    simp_rw [← Real.div_rpow (hg _) h.le]
    apply (Finset.sum_le_sum fun i _ => he i).trans
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,
      ← Finset.sum_div]
    linarith [(div_le_iff₀ h).mpr hs]
  exact (div_le_iff₀ (Real.rpow_pos_of_pos h θ)).mp hm

theorem fractional_total (G : Layout μ L h w) (periodic : Bool) (loc : S → Point μ L)
    (R : Finset S) (r : ℕ) (p : ℝ) (T : Tests d) (K ρ : Alg d) {Y θ : ℝ}
    (hy : 0 ≤ Y) (hs : testSum p T K ρ R ≤ (L:ℝ)^μ.D * Y)
    (ht : 0 < θ) (hu : θ ≤ 1) :
    (∑ a : G.Block, testSum p T K ρ (probe periodic loc R r a)^θ) ≤
      2*(L:ℝ)^μ.D * ((multiplicity μ r:ℝ)*Y)^θ := by
  apply fractional (fun _ => testSum_nn _ _ _ _ _) (by exact_mod_cast count_blocks G)
    (by positivity) _ ht hu
  refine (G.test_total periodic loc R r p T K ρ).trans ?_
  rw [mul_left_comm ((L:ℝ)^μ.D)]
  exact mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)

end Layout

end Barrier.Grid


