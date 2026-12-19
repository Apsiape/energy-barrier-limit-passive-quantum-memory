import Barrier.TestBasis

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

variable {b : Bounds} {β : ℝ} {h : Interaction d}

/-- Retain the original indexing, filling omitted terms by zero. -/
def internal (h : Interaction d) (P : Finset S) : Interaction d where
  count := h.count
  supp := h.supp
  term i := if h.supp i ⊆ P then h.term i else 0
  herm i := by split; exact h.herm i; exact isHermitian_zero
  localTerm i := by
    split
    · exact h.localTerm i
    · exact ⟨0,by ext; simp [embed]⟩

theorem internal_bound (hh : Bounded b β h) (P : Finset S) : Bounded b β (internal h P) := by
  refine ⟨hh.1,fun i => ⟨(hh.2 i).1,?_⟩⟩
  change ‖β • (if h.supp i ⊆ P then h.term i else 0)‖ ≤ _
  split
  · exact (hh.2 i).2
  · simpa using (zero_le_one.trans b.hJ)

def inside (h : Interaction d) (β : ℝ) (P : Finset S) := β • energy (internal h P)

/-- Assign scalar terms with empty support to the inside only. -/
def outside (h : Interaction d) (β : ℝ) (P : Finset S) :=
  ∑ i, if h.supp i ⊆ P then 0 else if Disjoint (h.supp i) P then β • h.term i else 0

def cutTerm (h : Interaction d) (β : ℝ) (P : Finset S) (i : Fin h.count) :=
  if h.supp i ⊆ P then 0 else if Disjoint (h.supp i) P then 0 else β • h.term i

def boundary (h : Interaction d) (β : ℝ) (P : Finset S) :=
  ∑ i, ‖cutTerm h β P i‖

theorem inside_eq (h : Interaction d) (β : ℝ) (P : Finset S) :
    inside h β P = ∑ i, if h.supp i ⊆ P then β • h.term i else 0 := by
  simp [inside,energy,internal,Finset.smul_sum,smul_ite]
  rfl

theorem inside_restrict {Q : Finset S} (hq : Q ⊆ P) :
    inside (internal h P) β Q = inside h β Q := by
  rw [inside_eq,inside_eq]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : h.supp i ⊆ Q
  · simp [internal,hi,hi.trans hq]
  · simp [internal,hi]

theorem cut_eq (h : Interaction d) (β : ℝ) (P : Finset S) :
    β • energy h - (inside h β P + outside h β P) = ∑ i, cutTerm h β P i := by
  rw [energy,Finset.smul_sum,inside_eq,outside,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by unfold cutTerm; split_ifs <;> simp

theorem cut_local (h : Interaction d) (β : ℝ) (P : Finset S) (i : Fin h.count) :
    Localizes (h.supp i) (cutTerm h β P i) := by
  unfold cutTerm
  split_ifs
  · intro; intros; exact Commute.zero_left _
  · intro; intros; exact Commute.zero_left _
  exact local_scale (term_local h i) _

theorem inside_support (h : Interaction d) (β : ℝ) (P : Finset S) :
    Supported d P (inside h β P) := by
  rw [inside_eq,support_iff_miss]
  intro x hx a b
  show _ * _ = _ * _
  rw [Matrix.sum_mul,Matrix.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split
  · next hi =>
      exact ((support_iff_miss.mp (h.localTerm i) x (fun e => hx (hi e)) a b).smul_left β).eq
  · simp

theorem outside_support (h : Interaction d) (β : ℝ) (P : Finset S) :
    Supported d Pᶜ (outside h β P) := by
  rw [outside,support_iff_miss]
  intro x hx a b
  have hx' : x ∈ P := by simpa using hx
  show _ * _ = _ * _
  rw [Matrix.sum_mul,Matrix.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with _ hi
  · simp
  · exact ((support_iff_miss.mp (h.localTerm i) x
      (fun e => Finset.disjoint_left.mp hi e hx') a b).smul_left β).eq
  · simp

theorem cut_herm (h : Interaction d) (β : ℝ) (P : Finset S) :
    (inside h β P + outside h β P).IsHermitian := by
  rw [inside_eq,outside,← Finset.sum_add_distrib]
  change star (∑ _, _) = _
  rw [star_sum]
  exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp [show star (h.term i) = h.term i from (h.herm i).eq]

theorem cut_ratio (hh : Bounded b β h) (P : Finset S) {s : ℝ} (hs : |s| ≤ s₀ b) :
    ‖ratioFlow (β • energy h) (inside h β P + outside h β P) s‖ ≤
      Real.exp (2 * boundary h β P * |s|) ∧
    ‖ratioFlow (inside h β P + outside h β P) (β • energy h) s‖ ≤
      Real.exp (2 * boundary h β P * |s|) :=
  short_change hh (cut_herm h β P) _ _ (cut_eq h β P) (fun i => (hh.2 i).1)
    (cut_local h β P) hs

theorem boundary_nonneg (h : Interaction d) (β : ℝ) (P : Finset S) :
    0 ≤ boundary h β P := Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem boundary_prefix {Q : Finset S} (hq : Q ⊆ P) :
    boundary h β Q ≤ boundary h β P + boundary (internal h P) β Q := by
  unfold boundary
  erw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : h.supp i ⊆ P
  · simp [internal,cutTerm,hi]
  by_cases hd : Disjoint (h.supp i) P
  · simp [internal,cutTerm,hi,hd,hd.mono_right hq,show ¬h.supp i ⊆ Q from fun e => hi (e.trans hq)]
  by_cases he : Disjoint (h.supp i) Q
  · simp [internal,cutTerm,hi,hd,he]
  simp [internal,cutTerm,hi,hd,he,show ¬h.supp i ⊆ Q from fun e => hi (e.trans hq)]

end Schatten
end Barrier

