import Barrier.PostTail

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


def detached (h : Interaction d) (P : Finset S) : Interaction d where
  count := h.count
  supp := h.supp
  term i := if h.supp i ⊆ P ∨ Disjoint (h.supp i) P then h.term i else 0
  herm i := by split; exact h.herm i; exact isHermitian_zero
  localTerm i := by
    split
    · exact h.localTerm i
    · exact ⟨0,by ext; simp [embed]⟩

theorem detached_bound (hh : Bounded b β h) (P : Finset S) : Bounded b β (detached h P) := by
  refine ⟨hh.1,fun i => ⟨(hh.2 i).1,?_⟩⟩
  change ‖β • (if h.supp i ⊆ P ∨ Disjoint (h.supp i) P then h.term i else 0)‖ ≤ _
  split
  · exact (hh.2 i).2
  · simpa using (zero_le_one.trans b.hJ)

theorem detached_eq (h : Interaction d) (β : ℝ) (P : Finset S) :
    β • energy (detached h P) = cutK h β P := by
  rw [energy,Finset.smul_sum,cutK,inside_eq,outside,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : h.supp i ⊆ P <;> by_cases hd : Disjoint (h.supp i) P <;> simp [detached,hi,hd]

theorem detached_inside (h : Interaction d) (β : ℝ) (P U : Finset S) :
    inside (detached h P) β U = cutK (internal h U) β P := by
  rw [inside_eq,← detached_eq,energy,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : h.supp i ⊆ U <;> by_cases hd : h.supp i ⊆ P ∨ Disjoint (h.supp i) P
    <;> simp [internal,detached,hi,hd]

/-- A crossing term lies in layer zero. Every term meeting a layer is contained
in the next one, and the retained region contains every layer through j. -/
structure Layers (h : Interaction d) (P U : Finset S) (j : ℕ) where
  layer : ℕ → Finset S
  start : ∀ i, ¬ h.supp i ⊆ P → ¬ Disjoint (h.supp i) P → h.supp i ⊆ layer 0
  mono : Monotone layer
  nextLayer : ∀ k, ∀ i, ¬ Disjoint (h.supp i) (layer k) → h.supp i ⊆ layer (k+1)
  stop : layer j ⊆ U

variable {U : Finset S} {j : ℕ}

theorem cut_same (l : Layers h P U j) (β : ℝ) :
    β • energy h - cutK h β P = inside h β U - cutK (internal h U) β P := by
  rw [cutK,cut_eq,inside,cutK,cut_eq]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : h.supp i ⊆ P
  · simp [internal,cutTerm,hi]
  by_cases hd : Disjoint (h.supp i) P
  · simp [internal,cutTerm,hd]
  have hu : h.supp i ⊆ U := (l.start i hi hd).trans ((l.mono (Nat.zero_le _)).trans l.stop)
  simp [internal,cutTerm,hu]

theorem layer_iterate (l : Layers h P U j) (β : ℝ)
    (n k : ℕ) (hn : n+k ≤ j) {u : Finset S} (hu : u ⊆ l.layer k)
    (X : Alg d) (hx : Localizes u X) :
    (ad (β • energy (detached h P)) ^ n) X =
    (ad (β • energy (internal (detached h P) U)) ^ n) X := by
  induction n generalizing k u X with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ,mul_apply_eq_comp,mul_apply_eq_comp,ad_apply,ad_apply,
      bracket_sum _ _ _ _ hx,bracket_sum _ _ _ _ hx,map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro i hi
    obtain ⟨x,hx',hi'⟩ := Finset.mem_biUnion.mp hi
    have he := l.nextLayer k i (fun e => Finset.disjoint_left.mp e
      (Finset.mem_filter.mp hi').2 (hu hx'))
    have hs : h.supp i ⊆ U := he.trans ((l.mono (by omega : k+1 ≤ j)).trans l.stop)
    have ht : (internal (detached h P) U).term i = (detached h P).term i :=
      ite_eq_left hs
    rw [ht]
    exact ih (k+1) (by omega) (Finset.union_subset he (hu.trans (l.mono k.le_succ))) _
      (local_bracket (local_scale (term_local (detached h P) i) β) hx)

end Schatten
end Barrier

