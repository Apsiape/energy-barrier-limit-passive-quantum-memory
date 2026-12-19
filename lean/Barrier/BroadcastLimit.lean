import Barrier.TailEntropy
import Barrier.Regularization
import Barrier.SymmetricRows

noncomputable section
open Matrix TwoD Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]

open Filter Topology

theorem cost_le_block {ρ : Op (A × B)} (h : State ρ) (n : ℕ) (hn : 1 ≤ n) :
    (n:ℝ) * EC ρ ≤ EF (copies ρ n) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from hn)
  rw [mul_comm,← le_div_iff₀ hp,EC]
  exact csInf_le (show BddBelow {y | ∃ k : ℕ, 1 ≤ k ∧ y = EF (copies ρ k) / (k : ℝ)} from
    ⟨0,by rintro _ ⟨k,_,rfl⟩; exact div_nonneg (h.copied k).EF_nonneg (by positivity)⟩)
    ⟨n,hn,rfl⟩

/-- It suffices to use rational insertion fractions 1/q and a multiple of
the common block length. After cancellation, the error is O(1/q). -/
def SparseInsertions : Prop :=
  ∀ (A B : Type) [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (m : ℕ), 1 ≤ m → ∀ (τ : Op (Registers A B m)) (η : Op (A × B)), State τ → State η →
    (∀ i, matchedPair τ i = η) →
    ∃ C : ℝ, ∀ q : ℕ, 2*m < q → ∀ ε : ℝ, 0 < ε →
      ∃ l : ℕ, 1 ≤ l ∧ EF (copies η (q*l)) ≤
        l * (EC τ + ((q:ℝ) - m) * EC η + C / q + ε)

theorem broadcast_of_sparse (h : SparseInsertions) : BroadcastBound := by
  intro A B _ _ _ _ m hm τ η ht he hp
  obtain ⟨C,hC⟩ := h A B m hm τ η ht he hp
  have hu (q : ℕ) (hq : 2*m < q) : (m:ℝ) * EC η ≤ EC τ + C / q := by
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨l,hl,hb⟩ := hC q hq ε hε
    have hl' : 0 < (l:ℝ) := by exact_mod_cast (show 0 < l from hl)
    have hq' : 1 ≤ q := by omega
    have hv := (cost_le_block he (q*l) (Nat.mul_pos hq' hl)).trans hb
    rw [Nat.cast_mul,mul_comm (q:ℝ),mul_assoc] at hv
    linarith [le_of_mul_le_mul_left hv hl']
  have hl : Tendsto (fun q : ℕ => EC τ + C / q) atTop (𝓝 (EC τ)) := by
    simpa using (tendsto_const_nhds (x := EC τ)).add (tendsto_const_nhds (x := C) |>.div_atTop
      tendsto_natCast_atTop_atTop)
  exact ge_of_tendsto hl ((eventually_gt_atTop (2*m)).mono hu)

theorem theoremD_of_sparse (h : SparseInsertions) : TheoremD_statement :=
  theoremD_of_broadcast (broadcast_of_sparse h)

end Barrier


