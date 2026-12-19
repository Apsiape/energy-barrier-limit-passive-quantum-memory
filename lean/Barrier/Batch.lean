import Barrier.FlagMix

noncomputable section
open Matrix TwoD Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]

open Filter Topology SquareTrace
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

variable {m : ℕ} {τ : Op (Registers A B m)} {η : Op (A × B)}

/-- Group d blocks of m pairs and (q−m)d independent pairs.
One copy of this batch has qd sites on each side. -/
def batch (τ : Op (Registers A B m)) (η : Op (A × B)) (q d : ℕ) :=
  paired (copies τ d) (copies η ((q-m)*d))

theorem batch_state (ht : State τ) (he : State η) (q d : ℕ) :
    State (batch τ η q d) := (ht.copied d).paired_state (he.copied _)

theorem large_multiple {k : ℕ} (hk : 0 < k) :
    Tendsto (fun d : ℕ => k*d) atTop atTop :=
  tendsto_atTop_mono (fun d => Nat.le_mul_of_pos_left d hk) tendsto_id

theorem batch_length (ht : State τ) (he : State η) {q : ℕ} (hq : m < q)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ d : ℕ, 0 < d ∧ EF (batch τ η q d) <
      d * (EC τ + ((q:ℝ)-m) * EC η + ε) := by
  let k := q - m
  have hk : 0 < k := Nat.sub_pos_of_lt hq
  have h := ht.cost_limit.add ((he.cost_limit.comp (large_multiple hk)).const_mul (k:ℝ))
  obtain ⟨d,hd,hd'⟩ := ((eventually_gt_atTop 0).and (h.eventually
    (gt_mem_nhds (show EC τ + (k:ℝ)*EC η < EC τ + k*EC η + ε by linarith)))).exists
  have hd₁ : (0:ℝ) < d := by exact_mod_cast hd
  have hk₁ : (0:ℝ) < k := by exact_mod_cast hk
  change EF (copies τ d) / d + k * (EF (copies η (k*d)) / (↑(k*d) : ℝ)) < _ at hd'
  have hk' : (k:ℝ) = (q:ℝ) - m := Nat.cast_sub hq.le
  refine ⟨d,hd,(EF_subadditive (ht.copied d) (he.copied (k*d))).trans_lt ?_⟩
  rw [← hk',mul_comm (d:ℝ),← div_lt_iff₀ hd₁,add_div]
  rw [Nat.cast_mul,mul_div_assoc',mul_div_mul_left _ _ hk₁.ne'] at hd'
  exact hd'

/-- Geometric part of Appendix A. The state may be any common random
reordering of the fixed batches. No entropy or cost is assumed. -/
def InsertionGeometry : Prop :=
  ∀ (A B : Type) [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (m : ℕ), 1 ≤ m → ∀ (τ : Op (Registers A B m)) (η : Op (A × B)), State τ → State η →
    (∀ i, matchedPair τ i = η) →
    ∃ C : ℝ, ∀ q : ℕ, 2*m < q → ∀ d : ℕ, 0 < d →
      ∀ᶠ t : ℕ in atTop, ∃ ω : Op (Registers A B (q*(d*t))), State ω ∧
        LocalMix (copies (batch τ η q d) t) ω ∧ purified (copies η (q*(d*t))) ω ≤ C/q

theorem witness_of_geometry (w : InsertionGeometry) : InsertionWitness := by
  intro A B _ _ _ _ m hm τ η ht he hp
  obtain ⟨C,hC⟩ := w A B m hm τ η ht he hp
  refine ⟨C,?_⟩
  intro q hq ε hε N
  let M := EC τ + ((q:ℝ)-m)*EC η + ε
  obtain ⟨d,hd,hb⟩ := batch_length ht he (show m < q by omega) hε
  let δ := d * M - EF (batch τ η q d)
  have hδ : 0 < δ := sub_pos.mpr hb
  obtain ⟨t,hN,hk,ω,hω,hw,hp'⟩ :=
    ((large_multiple hd |>.eventually (eventually_ge_atTop N)).and
      ((concentrate_copies (batch_state ht he q d) hδ hε).and (hC q hq d hd))).exists
  refine ⟨d*t,ω,hN,hω,hp', (hk.mix hw).mono (le_of_eq ?_) le_rfl⟩
  change Real.exp (t * (EF (batch τ η q d) + δ)) = Real.exp (↑(d*t) * M)
  rw [Nat.cast_mul]
  unfold δ
  congr 1
  ring

theorem broadcast_of_geometry (w : InsertionGeometry) : BroadcastBound :=
  broadcast_of_sparse (sparse_of_insertion (witness_of_geometry w))

theorem theoremD_of_geometry (w : InsertionGeometry) : TheoremD_statement :=
  theoremD_of_broadcast (broadcast_of_geometry w)

end Barrier


