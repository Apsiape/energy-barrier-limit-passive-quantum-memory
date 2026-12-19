import Barrier.ScheduleAdjoint

noncomputable section
open Matrix TwoD Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]

open TwoD.B Schatten
namespace Schedule
open Propagation
variable {d : Sites S} {F X Y : Finset S}
variable {H K J V W U R P T : Alg d}
variable {u v t p c M : ℝ}

open Filter Topology
variable {b C N τ : ℝ} {w : S → ℝ}

variable {a : Bounds} {β : ℝ} {h : Interaction d}


variable {Λ : Alg d → Alg d → Alg d → Prop}


theorem middle (hx : Separate h X F) (β : ℝ) :
    inside h β Fᶜ - endpoint h β X = inside h β (Fᶜ ∩ Xᶜ) := by
  rw [endpoint,energy,Finset.smul_sum,inside_eq,inside_eq,inside_eq,
    ← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : h.supp i ⊆ Xᶜ
  · simp [Finset.subset_inter_iff,hi]
  have he := hx i ((hit_iff h i X).mpr hi)
  simp [Finset.subset_inter_iff,hi,he]

theorem Plan.extend (q : Plan (Lists a d X F w) t U R V W)
    (ha : ActiveBound a β h) (hw : Weights h F w) (hs : Separate h X F)
    {G : Alg d} (hg : Supported d F G) (hG : G.IsHermitian) (hu : 0 ≤ u) :
    Plan (Lists a d X F w) (t+u)
      (travel (β • energy h + G) u * U) (travel (inside h β Fᶜ) u * R)
      (travel (inside h β Xᶜ + G) u * V) (travel (inside h β (Fᶜ ∩ Xᶜ)) u * W) := by
  have hh := q.step (.localPiece ha hw hs hg hG) hu
  rwa [middle hs,endpoint,show ∀ A B C : Alg d, A+B-(A-C) = C+B by intros; abel] at hh

theorem negative (H : Alg d) (u : ℝ) : travel (-H) (-u) = travel H u := by
  rw [travel_flow,travel_flow,Complex.ofReal_neg,neg_mul,neg_neg,flow_neg]

theorem Plan.signed (q : Plan (Lists a d X F w) t U R V W)
    (ha : ActiveBound a β h) (hw : Weights h F w) (hs : Separate h X F)
    {G : Alg d} (hg : Supported d F G) (hG : G.IsHermitian) (u : ℝ) :
    Plan (Lists a d X F w) (t+|u|)
      (travel (β • energy h + G) u * U) (travel (inside h β Fᶜ) u * R)
      (travel (inside h β Xᶜ + G) u * V) (travel (inside h β (Fᶜ ∩ Xᶜ)) u * W) := by
  rcases le_total 0 u with hu|hu
  · rw [abs_of_nonneg hu]
    exact q.extend ha hw hs hg hG hu
  have ha' : ActiveBound a (-β) h := ⟨ha.1,fun i => ⟨(ha.2 i).1,by
    rw [neg_smul,norm_neg]; exact (ha.2 i).2⟩⟩
  have hg' : Supported d F (-G) := by simpa using support_scalar hg (-1)
  rw [abs_of_nonpos hu]
  simpa only [inside,neg_smul,← neg_add,negative] using
    q.extend ha' hw hs hg' hG.neg (neg_nonneg.mpr hu)

end Schedule
end Barrier


