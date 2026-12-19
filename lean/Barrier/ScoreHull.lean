import Barrier.CommonInput
import Mathlib.Analysis.LocallyConvex.Separation
noncomputable section
open Matrix Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
open TwoD TwoD.B
namespace Barrier.Uniform
open Assembly
set_option linter.unusedSectionVars false
variable {A B E F Y Z I : Type} [Fintype A] [Fintype B] [Fintype E] [Fintype F]
  [Fintype Y] [Fintype Z] [Fintype I] [DecidableEq A] [DecidableEq B] [DecidableEq E]
  [DecidableEq F] [DecidableEq Y] [DecidableEq Z] [DecidableEq I]



variable {C D S : Type} [Fintype C] [Fintype D] [Fintype S] [DecidableEq C] [DecidableEq D] [DecidableEq S]

variable {X : Type} [TopologicalSpace X] {n : ℕ}

def below (g : Fin n → X → ℝ) : Set (Fin n → ℝ) :=
  {u | ∃ x, ∀ i, u i ≤ g i x}

theorem closed_below [CompactSpace X] (g : Fin n → X → ℝ) (hc : ∀ i, Continuous (g i)) :
    IsClosed (below g) := by
  let T : Set ((Fin n → ℝ) × X) := {p | ∀ i, p.1 i ≤ g i p.2}
  have ht : IsClosed T := by
    unfold T
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le ((continuous_apply i).comp continuous_fst)
      ((hc i).comp continuous_snd)
  have he : below g = Prod.fst '' T := by
    ext u
    constructor
    · rintro ⟨x,hx⟩
      exact ⟨(u,x),hx,rfl⟩
    · rintro ⟨⟨v,x⟩,h,rfl⟩
      exact ⟨x,h⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace T ht

theorem convex_below (g : Fin n → X → ℝ)
    (hm : ∀ x y a b, 0 ≤ a → 0 ≤ b → a+b = 1 →
      ∃ z, ∀ i, a * g i x + b * g i y ≤ g i z) : Convex ℝ (below g) := by
  rintro u ⟨x,hx⟩ v ⟨y,hy⟩ a b ha hb hab
  obtain ⟨z,hz⟩ := hm x y a b ha hb hab
  exact ⟨z,fun i => (add_le_add (mul_le_mul_of_nonneg_left (hx i) ha)
    (mul_le_mul_of_nonneg_left (hy i) hb)).trans (hz i)⟩

end Barrier.Uniform

