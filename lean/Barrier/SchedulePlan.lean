import Barrier.ScheduleRate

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


/-- A schedule together with the full, right, left and middle evolutions. -/
inductive Plan (Λ : Alg d → Alg d → Alg d → Prop) :
    ℝ → Alg d → Alg d → Alg d → Alg d → Prop where
  | nil : Plan Λ 0 1 1 1 1
  | step {H K J : Alg d} {t u : ℝ} {U R V W : Alg d} (h : Plan Λ t U R V W)
      (hg : Λ H K J) (hu : 0 ≤ u) :
      Plan Λ (t+u) (travel H u * U) (travel K u * R)
        (travel (H-J) u * V) (travel (K-J) u * W)

theorem Plan.run (h : Plan Λ t U R V W) (F : Finset S) : Run F Λ t U R := by
  induction h with
  | nil => exact .nil
  | step _ hg hu ih => exact ih.step hg hu

theorem undo (H : Alg d) (t : ℝ) : travel H t * travel (-H) t = 1 := by
  rw [travel_flow,travel_flow,neg_neg,flow_neg,← flow_add,neg_add_cancel,flow_zero]

theorem unframe_eq (H K J U R V W : Alg d) (u : ℝ) :
    travel (H-J) u * (frame H K J U R u - V*Wᴴ) * (travel (K-J) u)ᴴ =
    travel H u * U * (travel K u * R)ᴴ * (travel (K-J) u) * (travel (K-J) u)ᴴ -
    travel (H-J) u * V * (travel (K-J) u * W)ᴴ := by
  rw [frame,Matrix.mul_sub,Matrix.sub_mul,← Matrix.mul_assoc (travel (H-J) u) _ (travel (K-J) u),
    ← Matrix.mul_assoc (travel (H-J) u),undo,Matrix.one_mul,Matrix.conjTranspose_mul]
  simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]

theorem unframe_cost (g : Admissible X F Λ) (hΛ : Λ H K J) (hm : 0 ≤ M)
    (ht : Cost X F M (frame H K J U R u - V*Wᴴ) c) :
    Cost X F M (travel H u * U * (travel K u * R)ᴴ -
      travel (H-J) u * V * (travel (K-J) u * W)ᴴ) c := by
  have gen := g.generators hΛ
  have hr := travel_unitary (gen.reduced.sub (g.herm hΛ)) u
  have hb := ht.absorb hm (travel_support (g.left hΛ) u)
    (support_adj (travel_support (supported_sub gen.supp (g.right hΛ)) u))
    (travel_unitary (gen.full.sub (g.herm hΛ)) u) (adj_unitary hr)
  rwa [unframe_eq,Matrix.mul_assoc _ (travel (K-J) u),
    show travel (K-J) u * (travel (K-J) u)ᴴ = 1 from hr.2,Matrix.mul_one] at hb

end Schedule
end Barrier


