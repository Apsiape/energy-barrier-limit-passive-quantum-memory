import Barrier.Faithful
import Barrier.Reduction

noncomputable section
open Matrix TwoD
open scoped Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
    [DecidableEq A] [DecidableEq B] [DecidableEq S]

abbrev Registers (A B : Type) (k : ℕ) := (Fin k → A) × (Fin k → B)

/-- The same site in each of the two lists, tracing out every other pair. -/
def matchedPair {k : ℕ} (τ : Op (Registers A B k)) (i : Fin k) : Op (A × B) :=
  Matrix.of fun p q =>
    ∑ x : Registers A B k, if (x.1 i,x.2 i) = p then
      τ x (Function.update x.1 i q.1,Function.update x.2 i q.2) else 0

/-- Proof goal for Appendix A in the regularized-formation convention. -/
def BroadcastBound : Prop :=
  ∀ (A B : Type) [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (k : ℕ), 1 ≤ k → ∀ (τ : Op (Registers A B k)) (η : Op (A × B)), State τ → State η →
      (∀ i, matchedPair τ i = η) → (k:ℝ) * EC η ≤ EC τ

/-- Proof goal for the two lists of outputs. Only full-support inputs
occur in this goal, with a dimension-independent approximation constant. -/
def TwoLists : Prop :=
  ∃ K : ℝ, 0 < K ∧
    ∀ (A S B : Type) [Fintype A] [Fintype S] [Fintype B]
      [DecidableEq A] [DecidableEq S] [DecidableEq B] (ρ : Op (A × S × B)),
      State ρ → ρ.PosDef → ∀ k : ℕ, 1 ≤ k →
      ∃ (τ : Op (Registers A B k)) (η : Op (A × B)), State τ ∧ State η ∧
        (∀ i, matchedPair τ i = η) ∧ EF τ ≤ H (dropR (dropL ρ)) ∧
        variation η (ends ρ) ≤ min 1 (K * (k : ℝ)^2 * Real.sqrt (cmi ρ))

theorem radius_from_list {ρ σ : Op A} (h : State ρ) (g : State σ)
    {x K : ℝ} (hx : 0 ≤ x) (hk : 0 < K) (k : ℕ)
    (hv : variation ρ σ ≤ min 1 (K * (k:ℝ)^2 * Real.sqrt x)) :
    radius ρ σ ≤ min 1 (Real.sqrt (2 * K) * (k:ℝ) * x ^ (1/4:ℝ)) := by
  apply le_min (radius_le_one h g)
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by positivity,?_⟩
  have he : (x ^ (1/4:ℝ))^2 = Real.sqrt x := by
    rw [← Real.rpow_mul_natCast hx,Real.sqrt_eq_rpow]
    norm_num
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), he]
  linarith [hv.trans (min_le_right _ _), sq_nonneg (variation ρ σ)]

theorem theoremD_of_lists (hl : TwoLists) (hb : BroadcastBound) : TheoremD_statement := by
  obtain ⟨K,hK,lists⟩ := hl
  apply theoremD_of_blocks
  refine ⟨Real.sqrt (2*K),by positivity,?_⟩
  intro A S B _ _ _ _ _ _ ρ h
  apply costAt_faithful (by positivity) h
  intro ξ hg hp k hk
  obtain ⟨τ,η,ht,he,hm,hf,hv⟩ := lists A S B ξ hg hp k hk
  have ha := ((hb A B k hk τ η ht he hm).trans ht.EC_bounds.2).trans hf
  have hd : EC η ≤ H (dropR (dropL ξ)) / k := by
    rw [le_div_iff₀ (by exact_mod_cast (show 0 < k from hk) : 0 < (k:ℝ)),mul_comm]
    exact ha
  have hr := radius_from_list he hg.outer hg.cmi_nonneg hK k hv
  have hc := cost_change hg.outer he
  rw [radius_symm] at hc
  have hw := hc.trans (omegaD_mono hg.smaller_ge_one (Real.sqrt_nonneg _) hr (min_le_left _ _))
  linarith

end Barrier
