import Barrier.GridExpense
noncomputable section
open Matrix Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
open TwoD TwoD.B
namespace Barrier.Assembly
open Shell
set_option linter.unusedSectionVars false
variable {Ω I : Type} [DecidableEq Ω] [DecidableEq I] {U V : Finset I}
  {R S T A B X Y Z : Finset Ω}

/-- Conditional entropy decreases when more disjoint registers are retained. -/
structure Profile (Ω : Type) [DecidableEq Ω] where
  value : Finset Ω → ℝ
  strong : ∀ X Y Z, Y ⊆ Z → Disjoint X Z →
    value (X ∪ Z) - value Z ≤ value (X ∪ Y) - value Y

namespace Profile
variable (f : Profile Ω)

def changeAt (X Y : Finset Ω) := f.value (X ∪ Y) - f.value Y

/-- Mutual information with the reference up to a fixed additive constant. -/
def score (R Y : Finset Ω) := f.value Y - f.value (R ∪ Y)

def loss (X Y Z : Finset Ω) := f.changeAt X Y - f.changeAt X Z

theorem diff (R X Y : Finset Ω) :
    f.score R (X ∪ Y) - f.score R Y = f.loss X Y (R ∪ Y) := by
  unfold score loss changeAt
  rw [Finset.union_left_comm R X Y]
  ring

theorem mono (hd : Disjoint R Y) (hs : X ⊆ Y) : f.score R X ≤ f.score R Y := by
  unfold score
  linarith [f.strong R X Y hs hd]

theorem widen (h₁ : A ⊆ Y) (h₂ : R ∪ Y ⊆ B) (hd : Disjoint X B) :
    f.score R (X ∪ Y) - f.score R Y ≤ f.loss X A B := by
  rw [diff,loss,loss]
  exact sub_le_sub (f.strong X _ _ h₁
    (hd.mono_right (Finset.subset_union_right.trans h₂))) (f.strong X _ _ h₂ hd)

/-- One telescoping sum, with arbitrary earlier entries moved into the middle. -/
theorem batch (U : Finset I) (R T : Finset Ω) (x l u : I → Finset Ω)
    (hl : ∀ i ∈ U, l i ⊆ T)
    (hu : ∀ i ∈ U, R ∪ T ⊆ u i)
    (hp : ∀ i ∈ U, ∀ j ∈ U, i ≠ j → x j ⊆ u i)
    (hd : ∀ i ∈ U, Disjoint (x i) (u i)) :
    f.score R (U.biUnion x ∪ T) - f.score R T ≤
      ∑ i ∈ U, f.loss (x i) (l i) (u i) := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert i U hi ih =>
    have sub : U ⊆ insert i U := Finset.subset_insert _ _
    have he := Finset.mem_insert_self i U
    have hf := ih (fun j hj => hl j (sub hj)) (fun j hj => hu j (sub hj))
      (fun j hj k hk => hp j (sub hj) k (sub hk)) (fun j hj => hd j (sub hj))
    have hb : R ∪ (U.biUnion x ∪ T) ⊆ u i := by
      rw [Finset.union_left_comm]
      exact Finset.union_subset (Finset.biUnion_subset.mpr fun j hj =>
        hp i he j (sub hj) (by rintro rfl; contradiction)) (hu i he)
    have hg := f.widen ((hl i he).trans Finset.subset_union_right) hb (hd i he)
    rw [Finset.biUnion_insert,Finset.union_assoc,Finset.sum_insert hi]
    linarith

end Profile

end Barrier.Assembly


