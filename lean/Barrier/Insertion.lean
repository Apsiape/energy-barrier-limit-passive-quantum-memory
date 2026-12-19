import Barrier.Transfer

noncomputable section
open Matrix TwoD Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]

/-- At an inverse integer density, the error paid in distance is uniform in
the total length. The residual spectral mass can tend to zero separately. -/
def InsertionWitness : Prop :=
  ∀ (A B : Type) [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (m : ℕ), 1 ≤ m → ∀ (τ : Op (Registers A B m)) (η : Op (A × B)), State τ → State η →
    (∀ i, matchedPair τ i = η) →
    ∃ C : ℝ, ∀ q : ℕ, 2*m < q → ∀ ε : ℝ, 0 < ε → ∀ N : ℕ,
      ∃ (l : ℕ) (ω : Op (Registers A B (q*l))), N ≤ l ∧ State ω ∧
        purified (copies η (q*l)) ω ≤ C / q ∧
        Concentrated ω (Real.exp (l * (EC τ + ((q:ℝ)-m) * EC η + ε))) ε

theorem sparse_of_insertion (w : InsertionWitness) : SparseInsertions := by
  intro A B _ _ _ _ m hm τ η ht he hp
  obtain ⟨C,hC⟩ := w A B m hm τ η ht he hp
  have := he.left.inhabited
  let d := Real.log (Fintype.card A)
  have hd : 0 ≤ d := Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := A))
  refine ⟨4*C^2*d,?_⟩
  intro q hq ε hε
  have hq' : 0 < (q:ℝ) := by exact_mod_cast (by omega : 0 < q)
  let δ := ε / (4 * (1 + q*d))
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨N,hN⟩ := exists_nat_gt (4/ε)
  obtain ⟨l,ω,hl,ho,hp',hc⟩ := hC q hq δ hδ N
  have hl' : 4/ε < (l:ℝ) := hN.trans_le (by exact_mod_cast hl)
  have hl₀ : 0 < (l:ℝ) := (by positivity : (0:ℝ) < 4/ε).trans hl'
  refine ⟨l, by exact_mod_cast (show 0 < l by exact_mod_cast hl₀),?_⟩
  let M := EC τ + ((q:ℝ)-m) * EC η
  have hm' : (m:ℝ) ≤ q := by exact_mod_cast (by omega : m ≤ q)
  have hM : 0 ≤ M :=
    add_nonneg ht.EC_bounds.1 (mul_nonneg (sub_nonneg.mpr hm') he.EC_bounds.1)
  have hr : 1 ≤ Real.exp (l * (M+δ)) := Real.one_le_exp_iff.mpr (by positivity)
  have hb := Concentrated.formation (he.copied (q*l)) hr
    (Concentrated.change (he.copied (q*l)) ho hr hc)
  have heq : Real.log (Fintype.card (Fin (q*l) → A)) = q * (l:ℝ) * d := by
    rw [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Real.log_pow,Nat.cast_mul]
  rw [Real.log_exp,heq] at hb
  apply hb.trans
  have ha : δ * (4 * (1 + q*d)) = ε :=
    div_mul_cancel₀ _ (by positivity : 4 * (1 + (q:ℝ)*d) ≠ 0)
  have hk : 4 < (l:ℝ)*ε := (div_lt_iff₀ hε).mp hl'
  have hx := pow_le_pow_left₀ (show 0 ≤ purified (copies η (q*l)) ω from Real.sqrt_nonneg _) hp' 2
  have hy := mul_le_mul_of_nonneg_right hx (show 0 ≤ (q:ℝ) * l * d by positivity)
  have hz : (C/q)^2 * (q * (l:ℝ) * d) = l * (C^2*d/q) := by field_simp
  rw [hz] at hy
  change _ ≤ l * (M + 4*C^2*d/q + ε)
  have hlδ : (l:ℝ) * (δ * (4 * (1 + q*d))) = l * ε := by rw [ha]
  simp only [div_eq_mul_inv] at hy ⊢
  linarith only [hy,hk,hlδ,mul_nonneg hl₀.le hδ.le]

theorem theoremD_of_insertion (w : InsertionWitness) : TheoremD_statement :=
  theoremD_of_sparse (sparse_of_insertion w)

end Barrier


