import Barrier.RelativeState

noncomputable section
open Matrix TwoD Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]


open SquareTrace
namespace Schatten
variable {p q : ℝ} {X Y : Op A}

open TwoD.B
variable {d : Sites S} {P : Finset S}
variable {b : Bounds} {β : ℝ} {h : Interaction d} {s : ℝ}

open NormedSpace
variable {F : Super (Config d)} {a : ℝ}

/-- A bound by support size, stable under composition with short imaginary times. -/
def ScaleBound (b : Bounds) (a : ℝ) (F : Super (Config d)) : Prop :=
  ∀ k : ℕ, ∀ u : Finset S, u.card ≤ (k+1)*b.m₀ →
    ∀ X : Alg d, Localizes u X → ‖F X‖ ≤ a^(k+1) * ‖X‖

theorem post_iterate (hh : Bounded b β h) (ha : 0 < a) (hf : ScaleBound b a F)
    (n k : ℕ) (s : Finset S) (hs : s.card ≤ (k+1)*b.m₀)
    (X : Alg d) (hx : Localizes s X) :
    (k.factorial : ℝ) * ‖F ((ad (β • energy h) ^ n) X)‖ ≤
    adCost b ^ n * ((n+k).factorial : ℝ) * a^(n+k+1) * ‖X‖ := by
  induction n generalizing k s X with
  | zero =>
    simp only [pow_zero,Nat.zero_add,one_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hf k s hs X hx) (Nat.cast_nonneg _)
  | succ n ih =>
    let T := ad (β • energy h) ^ n
    let Y := fun i => bracket (β • h.term i) X
    have hp := adCost_pos b
    have hj : 0 < b.J₀ := lt_of_lt_of_le one_pos b.hJ
    have hstep (i : Fin h.count) :
        ((k+1).factorial : ℝ) * ‖F (T (Y i))‖ ≤
        adCost b ^ n * ((n+(k+1)).factorial : ℝ) * a^(n+(k+1)+1) * (2*b.J₀*‖X‖) := by
      have hu : (h.supp i ∪ s).card ≤ (k+1+1)*b.m₀ := by
        apply (Finset.card_union_le _ _).trans
        rw [Nat.succ_mul (k+1)]
        exact (Nat.add_le_add (hh.2 i).1 hs).trans_eq (Nat.add_comm _ _)
      apply (ih (k+1) _ hu _ (local_bracket (local_scale (term_local h i) β) hx)).trans
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply (bracket_norm _ _).trans
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hh.2 i).2 (by norm_num)) (norm_nonneg _)
    have hc : ((touching h s).card : ℝ) ≤ ((k:ℝ)+1)*b.m₀*b.I₀ := by
      exact_mod_cast (touching_card hh s).trans (Nat.mul_le_mul_right b.I₀ hs)
    rw [pow_succ, mul_apply_eq_comp, ad_apply, bracket_sum h β s X hx, map_sum,map_sum]
    apply le_of_mul_le_mul_left _ (show 0 < (k:ℝ) + 1 by positivity)
    rw [← mul_assoc, ← Nat.cast_one (R := ℝ), ← Nat.cast_add, ← Nat.cast_mul,
      ← Nat.factorial_succ]
    calc
      _ ≤ ((k+1).factorial : ℝ) * ∑ i ∈ touching h s, ‖F (T (Y i))‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ ∑ _i ∈ touching h s,
          adCost b ^ n * ((n+(k+1)).factorial : ℝ) * a^(n+(k+1)+1) * (2*b.J₀*‖X‖) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ => hstep i
      _ ≤ (((k:ℝ)+1)*b.m₀*b.I₀) *
          (adCost b ^ n * ((n+(k+1)).factorial : ℝ) * a^(n+(k+1)+1) * (2*b.J₀*‖X‖)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hc (by positivity)
      _ = _ := by
        rw [show n+1+k = n+(k+1) by omega, pow_succ]
        unfold adCost
        push_cast
        ring


end Schatten
end Barrier

