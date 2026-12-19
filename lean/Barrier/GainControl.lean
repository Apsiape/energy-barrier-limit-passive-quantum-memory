import Barrier.PurityGain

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

theorem steer_entry (X : Op (A × E)) (M : Op E) (a b : A) :
    steer X M a b = trace (M * block X a b) := by
  simp [steer,block,trace,Matrix.mul_apply]

theorem steer_trace (X : Op (A × E)) (M : Op E) :
    trace (steer X M) = trace (M * dropL X) := by
  have he : dropL X = ∑ a, block X a a := by
    ext i j
    simp [dropL,block,Matrix.sum_apply]
  change (∑ a, steer X M a a) = _
  simp_rw [steer_entry]
  rw [he,Matrix.mul_sum,trace_sum]

theorem gain_factor {P : POVM E} (hp : Informative P) {X : Op (A × E)}
    (h : State X) (hz : purityGain P X = 0) : X = dropR X ⊗ₖ dropL X := by
  have he (w) : steer X (P.effect w) = mass (steer X (P.effect w)) • dropR X := by
    apply (gap_formula (steer_positive h.1 P w) h.left).2
    rw [purityGain,← gap_sum _ h.left (steer_sum X P)] at hz
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
      (gap_formula (steer_positive h.1 P i) h.left).1)).mp hz w (Finset.mem_univ w)
  have hb (a b : A) : block X a b = dropR X a b • dropL X := by
    apply sub_eq_zero.mp
    apply hp
    intro w
    have hi : ((mass (steer X (P.effect w))) : ℂ) = trace (steer X (P.effect w)) :=
      Complex.ext rfl (Complex.nonneg_iff.mp (steer_positive h.1 P w).trace_nonneg).2
    rw [Matrix.mul_sub,Matrix.mul_smul,trace_sub,trace_smul,← steer_entry,he,
      Matrix.smul_apply,Complex.real_smul,hi,steer_trace,smul_eq_mul,mul_comm,sub_self]
  ext ⟨a,i⟩ ⟨b,j⟩
  exact congrArg (fun Z : Op E => Z i j) (hb a b)

theorem mi_zero_gain {P : POVM E} (hp : Informative P) {X : Op (A × E)}
    (h : State X) (hz : purityGain P X = 0) : mi X = 0 := by
  have he : H X = H (dropR X) + H (dropL X) :=
    (congrArg H (gain_factor hp h hz)).trans (H_tensor h.left h.right)
  rw [mi,he,sub_self]

theorem continuous_mi : ContinuousOn (mi (A := A) (B := E)) {X | State X} := by
  have hr : Continuous (dropR (A := A) (B := E)) := by
    apply continuous_matrix
    intro a b
    simp only [dropR,of_apply]
    fun_prop
  have hl : Continuous (dropL (A := A) (B := E)) := by
    apply continuous_matrix
    intro a b
    simp only [dropL,of_apply]
    fun_prop
  exact ((H_continuousOn.comp hr.continuousOn (fun _ h => State.left h)).add
    (H_continuousOn.comp hl.continuousOn (fun _ h => State.right h))).sub H_continuousOn

/-- Compactness gives a uniform coefficient at a fixed slack, with
no dependence on the alphabet carrying the conditioning variable. -/
theorem mi_from_gain (A : Type) [Fintype A] [DecidableEq A] {P : POVM E} (hp : Informative P)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ X : Op (A × E), State X → mi X ≤ ε + K * purityGain P X := by
  let s := {X : Op (A × E) | State X}
  let b := s ∩ {X | ε ≤ mi X}
  have hb : IsCompact b :=
    (compact_states (A := A × E)).of_isClosed_subset
      (compact_states.isClosed.isClosed_le (continuousOn_const (c := ε)) continuous_mi)
      inter_subset_left
  by_cases hn : b.Nonempty
  · obtain ⟨Y,hy,hY⟩ := hb.exists_isMinOn hn
      ((gain_continuous P).mono (inter_subset_left : b ⊆ s))
    have hh : 0 < purityGain P Y := (gain_nonneg hy.1 P).lt_of_ne (by
      intro he
      exact hε.not_ge ((show ε ≤ mi Y from hy.2).trans_eq (mi_zero_gain hp hy.1 he.symm)))
    let K := max 0 (2 * Real.log (Fintype.card A) / purityGain P Y)
    have hk : 0 ≤ K := le_max_left _ _
    refine ⟨K,hk,fun X hx => ?_⟩
    by_cases he : ε ≤ mi X
    · have hv := (div_le_iff₀ hh).mp (show 2 * Real.log (Fintype.card A) / purityGain P Y ≤ K
        from le_max_right _ _)
      have hg : purityGain P Y ≤ purityGain P X := hY (show X ∈ b from ⟨hx,he⟩)
      exact (hx.mi_upper.trans (hv.trans (mul_le_mul_of_nonneg_left hg hk))).trans
        (le_add_of_nonneg_left hε.le)
    · exact (not_le.mp he).le.trans (le_add_of_nonneg_right (mul_nonneg hk (gain_nonneg hx P)))
  · refine ⟨0,le_rfl,fun X hx => ?_⟩
    rw [zero_mul,add_zero]
    exact le_of_not_ge (fun he => hn ⟨X,hx,he⟩)

end Barrier


