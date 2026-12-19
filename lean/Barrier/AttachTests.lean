import Barrier.AttachBoundary

noncomputable section
open Matrix TwoD Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]

open TwoD.B Schatten
namespace Ancilla
variable {d : Sites S} {P Q : Finset S} {h : Interaction d}
variable {μ : Micro} {L : ℕ} {periodic : Bool} {loc : S → Point μ L}
variable [Nonempty A]

variable {p s β v : ℝ} {m : ℕ}


/-- The square sum in the original register order, with the reference on the left. -/
def squareTests (p : ℝ) (F : Tests d) (K : Alg d) (P : Finset S)
    (M : Op (A × Config d)) : ℝ :=
  ∑ x ∈ P, ∑ k, weighted p ((1 : Op A) ⊗ₖ K)
    (bracket ((1 : Op A) ⊗ₖ letter F x k) M) ^ 2

theorem attached_cost (hp : 0 < p) (F : Tests d) (K : Alg d) (P : Finset S)
    (M : Op (A × Config d)) :
    patchCost p (tests A F) (liftOp A d K) (here P) (QIT.reindexHom (split A d) M) =
      Real.sqrt (squareTests p F K P M) := by
  unfold patchCost testSquare squareTests here
  rw [Finset.sum_image (Option.some_injective S).injOn]
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun x _ => ?_)
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← lift_letter A F x k]
  exact congrArg (fun r : ℝ => r^2)
    (test_relabel (split A d) hp ((1 : Op A) ⊗ₖ K) ((1 : Op A) ⊗ₖ letter F x k) M)

def distance (p : ℝ) (K : Alg d) (P : Finset S) (M : Op (A × Config d)) :=
  avoid p (liftOp A d K) (here P) (QIT.reindexHom (split A d) M)

theorem attached_exchange (hl : LocalBounds μ L periodic loc h) (hp : 1 < p)
    (hs : 1/p ≤ s₀ (uniformBounds μ)) (F : Tests d) (M : Op (A × Config d))
    (xs : List S) (hx : xs.Nodup)
    (hv : ∀ ys zs : List S, xs = ys ++ zs →
      boundary h μ.β xs.toFinset + boundary (internal h xs.toFinset) μ.β zs.toFinset ≤ v) :
    distance p (μ.β • energy h) xs.toFinset M ≤
      (μ.dim : ℝ)^3 * Real.sqrt xs.toFinset.card *
      Real.sqrt (squareTests p F (μ.β • energy h) xs.toFinset M) * Real.exp (12 * v * (1/p)) := by
  have hb : Bounded (uniformBounds (wide μ (sites A d))) μ.β (terms A h) := by
    refine ⟨fun x => ⟨Finset.le_sup (f := (sites A d).dim) (Finset.mem_univ x),?_⟩,fun i => ⟨?_,?_⟩⟩
    · cases x with
      | none => rw [incidence_none]; exact Nat.zero_le _
      | some x => rw [incidence_some]; exact (hl.toBounded.1 x).2
    · change (here (h.supp i)).card ≤ _
      rw [card_here]
      exact (hl.toBounded.2 i).1
    change ‖μ.β • liftOp A d (h.term i)‖ ≤ _
    rw [← lift_real]
    exact (NonUnitalStarAlgHom.norm_apply_le _ _).trans (hl.toBounded.2 i).2
  have hd : ∀ x ∈ (xs.map some).toFinset, (sites A d).dim x ≤ μ.dim := by
    rw [here_list]
    rintro (_|x) hx
    · exact (none_out hx).elim
    exact (hl.2.1 x).1
  have he := boundary_on hp hb hs (tests A F) (QIT.reindexHom (split A d) M)
    (xs.map some) (hx.map (Option.some_injective _)) hd (boundary_lift A hv)
  rw [here_list,card_here,terms_energy,← lift_real,attached_cost (zero_lt_one.trans hp)] at he
  exact he

end Ancilla
end Barrier

