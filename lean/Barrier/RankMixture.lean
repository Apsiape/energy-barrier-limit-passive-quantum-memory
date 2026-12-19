import Barrier.ResolutionLocal

noncomputable section
open Matrix TwoD Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]

open Filter Topology SquareTrace
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

variable {C D E F : Type} [Fintype C] [Fintype D] [Fintype E] [Fintype F]
  [DecidableEq C] [DecidableEq D] [DecidableEq E] [DecidableEq F]



namespace SchmidtTrial

/-- Closed rank sublevels, by persistence of a maximal independent column family. -/
theorem closed_rank (j : ℕ) : IsClosed {M : Op A | M.rank ≤ j} := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro M hM
  obtain ⟨κ,a,ha,hs,hi⟩ := exists_linearIndependent' ℂ M.col
  let : Fintype κ := Fintype.ofInjective a ha
  have hcard : j < Fintype.card κ := by
    rw [← finrank_span_eq_card hi,hs,← Matrix.rank_eq_finrank_span_cols]
    exact lt_of_not_ge hM
  have hc : Continuous (fun N : Op A => N.col ∘ a) := by
    refine continuous_pi fun k => continuous_pi fun i => ?_
    change Continuous (fun N : Op A => N i (a k))
    fun_prop
  filter_upwards [hc.continuousAt.eventually hi.eventually] with N hN
  change LinearIndependent ℂ (N.col ∘ a) at hN
  change ¬ N.rank ≤ j
  rw [Matrix.rank_eq_finrank_span_cols]
  rw [← finrank_span_eq_card hN] at hcard
  exact not_le_of_gt (hcard.trans_le
    (Submodule.finrank_mono (Submodule.span_mono (Set.range_comp_subset_range _ _))))

/-- Mixtures of normalized pure states of Schmidt rank at most j. -/
def states (A B : Type) [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] (j : ℕ) :=
  convexHull ℝ {ρ : Op (A × B) | Pure ρ ∧ (dropR ρ).rank ≤ j}

theorem compact (j : ℕ) : IsCompact (states A B j) := by
  have hc : Continuous (dropR (A := A) (B := B)) := by
    apply continuous_matrix
    intro i k
    simp only [dropR, of_apply]
    fun_prop
  exact compact_hull (compact_pure.inter_right ((closed_rank j).preimage hc))

theorem state {j : ℕ} {ρ : Op (A × B)} (h : ρ ∈ states A B j) : State ρ := by
  obtain ⟨I,_,p,X,hp,hs,hx,rfl⟩ := mem_convexHull_iff_exists_fintype.mp h
  have hh (i) : State (X i) := (hx i).1.1
  refine ⟨posSemidef_sum _ (fun i _ => (hh i).1.smul (hp i)),?_⟩
  simp only [trace_sum,trace_smul,(hh _).2,Complex.real_smul,mul_one,← Complex.ofReal_sum,hs,
    Complex.ofReal_one]

end SchmidtTrial
end Barrier


