import Barrier.Regroup

noncomputable section
open Matrix TwoD Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]

open Filter Topology SquareTrace
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

variable {m : ℕ} {τ : Op (Registers A B m)} {η : Op (A × B)} {C : ℝ}

/-- One insertion in a reservoir of n identical pairs. The coefficient
is independent of the reservoir size. -/
def OneInsertion (τ : Op (Registers A B m)) (η : Op (A × B)) (C : ℝ) : Prop :=
  ∀ n : ℕ, m ≤ n → ∃ Y : Op (Registers A B (m+n)),
    LocalMix (paired τ (copies η n)) Y ∧ purified (copies η (m+n)) Y ≤ C / n

theorem insert_many (ht : State τ) (he : State η) (hC : 0 ≤ C) (hi : OneInsertion τ η C)
    (n : ℕ) (hn : m ≤ n) (l : ℕ) :
    ∃ Y : Op (Registers A B (m*l+n)), LocalMix (paired (copies τ l) (copies η n)) Y ∧
      purified (copies η (m*l+n)) Y ≤ l * (C / n) := by
  induction l with
  | zero =>
    rw [Nat.mul_zero, Nat.zero_add]
    refine ⟨_,mix_empty τ (copies η n),?_⟩
    have h := purified_weight (he.copied n) (he.copied n) (M := 0) (by simp)
    simp [weightSq] at h
    simp [h]
  | succ l ih =>
    obtain ⟨X,hX,hP⟩ := ih
    have hx := hX.state ((ht.copied _).paired_state (he.copied _))
    rw [Nat.mul_succ, Nat.add_comm (m*l) m, Nat.add_assoc]
    obtain ⟨Y,hy,hy'⟩ := hi (m*l+n) (by omega)
    obtain ⟨Z,hz,hz'⟩ := hy.lift (ht.paired_state (he.copied _)) (ht.paired_state hx)
    refine ⟨Z,((mix_first τ l).pairRight _).trans ((LocalMix.assoc _ _ _).trans
      ((LocalMix.pairLeft τ hX).trans hz)),?_⟩
    have hs := hy.state (ht.paired_state (he.copied _))
    apply (purified_triangle (he.copied _) hs (hz.state (ht.paired_state hx))).trans
    rw [Nat.cast_succ,add_mul,one_mul,add_comm ((l:ℝ)*_)]
    refine add_le_add (hy'.trans ?_) (hz'.trans ((purified_paired (he.copied _) hx ht).trans hP))
    by_cases hn' : n = 0
    · have hm : m = 0 := by omega
      simp [hm,hn']
    exact div_le_div_of_nonneg_left hC (by positivity) (by exact_mod_cast (show n ≤ m*l+n by omega))

def SingleGeometry : Prop :=
  ∀ (A B : Type) [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (m : ℕ), 1 ≤ m → ∀ (τ : Op (Registers A B m)) (η : Op (A × B)), State τ → State η →
    (∀ i, matchedPair τ i = η) → ∃ C : ℝ, 0 ≤ C ∧ OneInsertion τ η C

theorem geometry_of_single (w : SingleGeometry) : InsertionGeometry := by
  intro A B _ _ _ _ m hm τ η ht he hp
  obtain ⟨C,hC,hi⟩ := w A B m hm τ η ht he hp
  refine ⟨2*C,?_⟩
  intro q hq d hd
  filter_upwards [eventually_gt_atTop 0] with t ht'
  let l := d*t
  have hl : 0 < l := Nat.mul_pos hd ht'
  have hl' : (0:ℝ) < l := by exact_mod_cast hl
  have hqm : m < q-m := by omega
  have hn : m ≤ (q-m)*l := hqm.le.trans (Nat.le_mul_of_pos_right _ hl)
  have hb : q*l = m*l+(q-m)*l := by rw [← Nat.add_mul,Nat.add_sub_of_le (by omega)]
  change ∃ Y : Op (Registers A B (q*l)), State Y ∧ _ ∧ _
  rw [hb]
  obtain ⟨Y,hy,hy'⟩ := insert_many ht he hC hi _ hn l
  refine ⟨Y,hy.state ((ht.copied _).paired_state (he.copied _)),(mix_batch τ η q d t).trans hy,
    hy'.trans ?_⟩
  have hu : 0 < (↑(q-m) : ℝ) := by exact_mod_cast (show 0 < q-m by omega)
  have hv : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hw : (q:ℝ) ≤ 2 * ↑(q-m) := by exact_mod_cast (show q ≤ 2 * (q-m) by omega)
  rw [Nat.cast_mul (q-m) l]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hw hC]

theorem theoremD_of_single (w : SingleGeometry) : TheoremD_statement :=
  theoremD_of_geometry (geometry_of_single w)

end Barrier


