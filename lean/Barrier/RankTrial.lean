import Barrier.RankOneMixed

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



namespace SchmidtTrial

open RingRecord Shell
variable {G : Type} [Fintype G] [DecidableEq G]

def score (τ : Op (Live (A × B × C) D E G I J)) (j : ℕ) :=
  cost (leftTwo (ends (regroup τ))) j + Real.sqrt (1+j) * bar τ ^ (1/4:ℝ)

def localCost (τ : Op (Live (A × B × C) D E G I J)) :=
  sInf (score τ '' Set.Icc 1 (Fintype.card A))

theorem card {τ : Op (Live (A × B × C) D E G I J)} (h : State τ) :
    1 ≤ Fintype.card A := by
  have := h.left.left.inhabited
  exact Fintype.card_pos

theorem least {τ : Op (Live (A × B × C) D E G I J)} (h : State τ) :
    IsLeast (score τ '' Set.Icc 1 (Fintype.card A)) (localCost τ) :=
  ((Set.finite_Icc _ _).image (score τ)).isCompact.isLeast_sInf ⟨_,1,⟨le_rfl,card h⟩,rfl⟩

theorem trial {τ : Op (Live (A × B × C) D E G I J)} (h : State τ) :
    localCost τ ≤ rankOne τ := by
  have he : score τ 1 = rankOne τ := by
    unfold score rankOne
    rw [cost_one]
    norm_num
  exact (least h).2 ⟨1,⟨le_rfl,card h⟩,he⟩

end SchmidtTrial
end Barrier


