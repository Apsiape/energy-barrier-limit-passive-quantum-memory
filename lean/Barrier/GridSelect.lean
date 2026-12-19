import Barrier.GridBound
import Mathlib.MeasureTheory.Integral.Average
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

abbrev Answers (G : Layout μ L h w) (d : Sites S) (periodic : Bool)
    (loc : S → Point μ L) (R : Finset S) :=
  (a : G.Block) → POVM (Piece d (border periodic loc R a 4 6))

def amount (t : ℝ) (Q : G.Answers d periodic loc R) (ρ : Alg d) :=
  ∑ a : G.Block, RingRecord.cost (Q a) (vector (view periodic loc R a ρ) t)

def expense (G : Layout μ L h w) (periodic : Bool) (loc : S → Point μ L)
    (R : Finset S) (ρ : Alg d) :=
  ∑ a : G.Block, ∫ t, best (view periodic loc R a ρ) t ∂edgeLaw

/-- Use a single power in the canonical purification for both families. -/
theorem select (G : Layout μ L h w) (periodic : Bool) (loc : S → Point μ L)
    (R : Finset S) (hρ : State ρ) {ε : ℝ} (he : 0 < ε) :
    ∃ t ∈ Set.Ioc (-1:ℝ) 1, ∃ Q : G.Answers d periodic loc R,
      amount t Q ρ ≤ G.expense periodic loc R ρ + (L:ℝ)^μ.D * ε := by
  let f (a : G.Block) := best (view periodic loc R a ρ)
  have hi (a : G.Block) : Integrable (f a) edgeLaw :=
    best_integrable (view_state _ _ _ _ hρ)
  have hf : Integrable (fun t => ∑ a, f a t) edgeLaw :=
    integrable_finsetSum _ (fun a _ => hi a)
  have hz : edgeLaw (Set.Ioc (-1:ℝ) 1)ᶜ = 0 := by
    rw [edgeLaw,Measure.smul_apply,Measure.restrict_apply (measurableSet_Ioc.compl)]
    simp
  obtain ⟨t,ht,hb⟩ := exists_notMem_null_le_integral hf hz
  rw [integral_finsetSum _ (fun a _ => hi a)] at hb
  choose Q hQ using fun a : G.Block => best_approx (view periodic loc R a ρ) t he
  refine ⟨t,not_not.mp ht,Q,?_⟩
  unfold amount
  apply (Finset.sum_le_sum (fun a _ => (hQ a).le)).trans
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact add_le_add hb (mul_le_mul_of_nonneg_right (by exact_mod_cast G.count_blocks) he.le)

end Layout

end Barrier.Grid


