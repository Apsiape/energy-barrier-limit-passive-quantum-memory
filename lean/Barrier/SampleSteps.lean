import Barrier.SerialPOVM

noncomputable section
open Matrix TwoD Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]

open Filter Topology SquareTrace
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

variable {m q k n N : ℕ}


theorem potential_any {X : J → Op (Fin N → A)} (hx : ∀ z, (X z).PosSemidef)
    (hs : State (∑ z, X z)) {B : ℝ} (hb : ∀ T : Op A, T.PosSemidef →
      branchPurity T ≤ B * mass T) (i : Fin N) :
    0 ≤ potential X i ∧ potential X i ≤ B := by
  cases N with
  | zero => exact Fin.elim0 i
  | succ n => exact potential_bounds hx hs hb i

theorem symmetric_step (P : POVM (Fin m → A)) {ε K B : ℝ} (hk : 0 ≤ K)
    (hg : ∀ T : Op (Fin (m+1) → A), T.PosSemidef →
      deficit T ≤ ε * mass T + K * ∑ i, purityGain P (splitSite T i))
    (hb : ∀ T : Op A, T.PosSemidef → branchPurity T ≤ B * mass T)
    (l : ℕ) (X : J → Op (Fin ((m+1)+l*m) → A))
    (hx : ∀ z, (X z).PosSemidef) (hs : State (∑ z, X z)) (h : SymmetricFamily X)
    (hf : ¬ trial X (m+1) (l*m) (2*ε)) :
    ∀ i, K * (m+1:ℝ) * potential X i + l * ε ≤ K * (m+1:ℝ) * B := by
  induction l generalizing J with
  | zero =>
    intro i
    rw [Nat.cast_zero,zero_mul ε,add_zero]
    have hp := potential_any hx hs hb i
    exact mul_le_mul_of_nonneg_left hp.2 (by positivity)
  | succ l ih =>
    intro i
    let n := m + l*m
    have hq : n+1 = m+1+l*m := by unfold n; omega
    have hn : n+1+m = m+1+(l+1)*m := by rw [Nat.succ_mul]; omega
    let b : Partition (n+1) m (m+1+(l+1)*m) := finSumFinEquiv.trans (finCongr hn)
    let e := b.trans (Equiv.swap (b (.inl 0)) i)
    have he : e (.inl 0) = i := Equiv.swap_apply_left (b (.inl 0)) i
    let d : Partition (m+1) n (m+1+(l+1)*m) := (pivot 0 0).trans e
    have hh := deficit_step h hx hs hg e d 0
    rw [he] at hh
    have hl : 2 * ε < ∑ z, deficit (dropR (cutRows d (X z))) := by
      apply lt_of_not_ge
      intro ht
      apply hf
      have hd := trial_now X d ht
      exact (congrArg (fun r => trial X (m+1) r (2*ε))
        (show (l+1)*m = n by rw [Nat.succ_mul,Nat.add_comm])).mpr hd
    have hm : ¬ trial (afterRows X e P) (m+1) (l*m) (2*ε) := by
      intro ht
      apply hf
      exact (congrArg (fun r => trial X (m+1) r (2*ε)) (Nat.succ_mul l m)).mpr
        (trial_extend X e P ht)
    have hi : ∀ (Y : J × Fin P.count → Op (Fin (n+1) → A)),
        (∀ z, (Y z).PosSemidef) → State (∑ z, Y z) → SymmetricFamily Y →
        ¬ trial Y (m+1) (l*m) (2*ε) →
        ∀ j, K * (m+1:ℝ) * potential Y j + l * ε ≤ K * (m+1:ℝ) * B := by
      rw [hq]
      exact fun Y hy hsy hY hfy => ih Y hy hsy hY hfy
    have hnext := hi _ (after_positive hx e P) (after_state hs e P) (h.after e P) hm 0
    rw [Nat.cast_succ]
    linarith

end Barrier


