import Barrier.BlockCentered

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


structure Admissible (X F : Finset S) (Λ : Alg d → Alg d → Alg d → Prop) : Prop where
  generators : ∀ {H K J}, Λ H K J → Generators F H K
  herm : ∀ {H K J}, Λ H K J → J.IsHermitian
  right : ∀ {H K J}, Λ H K J → Supported d Fᶜ J
  left : ∀ {H K J}, Λ H K J → Supported d Xᶜ (H-J)

/-- A common family of permitted generators, with a fresh choice at every step. -/
inductive Run (F : Finset S) (Λ : Alg d → Alg d → Alg d → Prop) : ℝ → Alg d → Alg d → Prop where
  | nil : Run F Λ 0 1 1
  | step {H K J : Alg d} {t u : ℝ} {U R : Alg d} (h : Run F Λ t U R) (hg : Λ H K J) (hu : 0 ≤ u) :
      Run F Λ (t+u) (travel H u * U) (travel K u * R)
  | gate {t : ℝ} {V W U R : Alg d} (h : Run F Λ t U R) (hv : Gate F V W) :
      Run F Λ t (V * U) (W * R)

theorem Run.time (h : Run F Λ t U R) : 0 ≤ t := by
  induction h with
  | nil => exact le_rfl
  | step _ _ hu ih => exact add_nonneg ih hu
  | gate _ _ ih => exact ih

theorem Run.join (g : Run F Λ p P T) (h : Run F Λ t U R) :
    Run F Λ (t+p) (P*U) (T*R) := by
  induction g with
  | nil => simpa using h
  | step _ hg hu ih => rw [← add_assoc,Matrix.mul_assoc,Matrix.mul_assoc]; exact ih.step hg hu
  | gate _ hv ih => rw [Matrix.mul_assoc,Matrix.mul_assoc]; exact ih.gate hv

theorem Run.units (h : Run F Λ t U R) (g : Admissible X F Λ) :
    U ∈ unitary (Alg d) ∧ R ∈ unitary (Alg d) ∧ Supported d Fᶜ R := by
  induction h with
  | nil => exact ⟨one_mem _,one_mem _,one_support _ _⟩
  | step _ hg _ ih =>
    have g := g.generators hg
    exact ⟨mul_mem (travel_unitary g.full _) ih.1,mul_mem (travel_unitary g.reduced _) ih.2.1,
      support_prod (travel_support g.supp _) ih.2.2⟩
  | gate _ hv ih =>
    refine ⟨mul_mem hv.unit ih.1,?_⟩
    rcases hv.pair with ⟨rfl,hs⟩|⟨rfl,_⟩
    · exact ⟨mul_mem hv.unit ih.2.1,support_prod hs ih.2.2⟩
    simpa using ih.2

theorem Run.prefix (h : Run F Λ p P T) (hg : Λ H K J) (hu : 0 ≤ u) :
    Run F Λ (u+p) (P * travel H u) (T * travel K u) := by
  simpa using h.join ((Run.nil (F := F) (Λ := Λ)).step hg hu)

theorem Run.insert (h : Run F Λ p P T) (g : Gate F V W) :
    Run F Λ p (P * V) (T * W) := by
  simpa using h.join ((Run.nil (F := F) (Λ := Λ)).gate g)


end Schedule
end Barrier


