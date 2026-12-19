import Barrier.CostPaths
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

noncomputable section
open Matrix TwoD Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]

open Filter Topology SquareTrace
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

variable {C D E F : Type} [Fintype C] [Fintype D] [Fintype E] [Fintype F]
  [DecidableEq C] [DecidableEq D] [DecidableEq E] [DecidableEq F]


namespace RingRecord

variable {X P R W T Z : Type} [Fintype X] [Fintype P] [Fintype R] [Fintype W] [Fintype T]
  [Fintype Z] [DecidableEq X] [DecidableEq P] [DecidableEq R] [DecidableEq W]
  [DecidableEq T] [DecidableEq Z]


open DoubleCut MeasureTheory


variable {ρ : Op (Live (X × P) R S W T F)}

/-- Infimum over all finite POVMs on the second primed ring. -/
def best (ρ : Op (Live (X × P) R S W T F)) (t : ℝ) :=
  ⨅ Q : POVM S, cost Q (vector ρ t)

theorem lower (h : State ρ) (t : ℝ) :
    BddBelow (range fun Q : POVM S => cost Q (vector ρ t)) := by
  refine ⟨0,?_⟩
  rintro _ ⟨Q,rfl⟩
  exact cost_nonneg Q (vector_pure h t).1

theorem best_nonneg (h : State ρ) (t : ℝ) : 0 ≤ best ρ t := by
  let : Nonempty (POVM S) := ⟨trivialPOVM S⟩
  exact le_ciInf fun Q => cost_nonneg Q (vector_pure h t).1

theorem best_le (h : State ρ) (Q : POVM S) (t : ℝ) : best ρ t ≤ cost Q (vector ρ t) :=
  ciInf_le (lower h t) Q

theorem best_approx (ρ : Op (Live (X × P) R S W T F)) (t : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ Q : POVM S, cost Q (vector ρ t) < best ρ t + ε := by
  let : Nonempty (POVM S) := ⟨trivialPOVM S⟩
  by_contra! hh
  exact (lt_irrefl (best ρ t)) ((lt_add_of_pos_right _ he).trans_le (le_ciInf hh))

theorem best_upper (h : State ρ) : UpperSemicontinuous (best ρ) := by
  let : Nonempty (POVM S) := ⟨trivialPOVM S⟩
  exact upperSemicontinuous_ciInf (f := fun Q t => cost Q (vector ρ t)) (lower h)
    (fun Q => (cost_cont Q h).upperSemicontinuous)

theorem best_integrable (h : State ρ) : Integrable (best ρ) edgeLaw := by
  let Q := trivialPOVM S
  apply (edgeLaw_integrable (cost_cont Q h)).mono' (best_upper h).measurable.aestronglyMeasurable
  exact Eventually.of_forall fun t => by
    rw [Real.norm_of_nonneg (best_nonneg h t)]
    exact best_le h Q t

theorem best_direct :
    ∃ K : ℝ, 0 < K ∧ ∀ (X P R S W T F : Type)
      [Fintype X] [Fintype P] [Fintype R] [Fintype S] [Fintype W] [Fintype T] [Fintype F]
      [DecidableEq X] [DecidableEq P] [DecidableEq R] [DecidableEq S]
      [DecidableEq W] [DecidableEq T] [DecidableEq F]
      (ρ : Op (Live (X × P) R S W T F)), State ρ → ∀ t, best ρ t ≤
        delta (joinLeft ρ) t + delta (joinLeft (joinLeft ρ)) t +
        K * recordSize (X × P) R S *
          (delta ρ t ^ (1/9 : ℝ) + delta (joinLeft ρ) t ^ (1/8 : ℝ)) := by
  obtain ⟨K,hk,hd⟩ := direct
  refine ⟨K,hk,?_⟩
  intro X P R S W T F _ _ _ _ _ _ _ _ _ _ _ _ _ _ ρ h t
  obtain ⟨Q,hQ⟩ := hd _ _ _ _ _ _ _ _ (vector_pure h t)
  erw [first_delta h t,second_delta h t,third_delta h t] at hQ
  exact (best_le h Q t).trans hQ

end RingRecord
end Barrier

