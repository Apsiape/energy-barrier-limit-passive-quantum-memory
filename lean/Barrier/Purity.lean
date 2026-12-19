import Barrier.Tomography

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

theorem compact_states : IsCompact {ρ : Op A | State ρ} := by
  have hc : Continuous (dropR (A := A) (B := A)) := by
    apply continuous_matrix
    intro i j
    simp only [dropR,of_apply]
    fun_prop
  have he : {ρ : Op A | State ρ} = dropR '' {ψ : Op (A × A) | Pure ψ} := by
    ext ρ
    exact ⟨fun h => State.purifier h, by rintro ⟨ψ,h,rfl⟩; exact h.1.left⟩
  rw [he]
  exact compact_pure.image hc

theorem mass_continuous : Continuous (mass (ι := A)) := by
  unfold mass
  fun_prop

theorem hsSq_continuous : Continuous (hsSq (ι := A)) := by
  unfold hsSq
  fun_prop

/-- Probability times the purity after normalization. At mass zero
the expression is zero by the division convention. -/
def branchPurity (X : Op A) := hsSq X / mass X

theorem purity_state {X : Op A} (h : State X) : branchPurity X = hsSq X := by
  simp [branchPurity,mass,h.2]

theorem purity_nonneg {X : Op A} (h : X.PosSemidef) : 0 ≤ branchPurity X :=
  div_nonneg (overlap_nonneg X) (Complex.nonneg_iff.mp h.trace_nonneg).1

theorem purity_scale (X : Op A) (p : ℝ) : branchPurity (p • X) = p * branchPurity X := by
  have hm : mass (p • X) = p * mass X := by
    rw [mass,mass,trace_smul,Complex.real_smul,Complex.re_ofReal_mul]
  unfold branchPurity
  rw [hm]
  change overlap (p • X) (p • X) / _ = _ * (overlap X X / _)
  rw [overlap_smul_left,overlap_smul_right]
  by_cases hp : p = 0
  · simp [hp]
  rw [mul_div_assoc,mul_div_mul_left _ _ hp]

theorem purity_budget (A : Type) [Fintype A] [DecidableEq A] :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ X : Op A, X.PosSemidef → branchPurity X ≤ K * mass X := by
  obtain ⟨K,hK⟩ := (compact_states (A := A)).bddAbove_image hsSq_continuous.continuousOn
  refine ⟨max 0 K,le_max_left _ _,?_⟩
  intro X h
  rcases mass_pos_or_zero h with hp|hz
  · have hs := unscale_state h hp
    have hh : branchPurity ((mass X)⁻¹ • X) ≤ max 0 K :=
      (purity_state hs).trans_le ((hK ⟨_,hs,rfl⟩).trans (le_max_right _ _))
    rw [purity_scale,inv_mul_le_iff₀ hp,mul_comm (mass X)] at hh
    exact hh
  · subst X
    simp [branchPurity,mass]

theorem purity_continuous : ContinuousOn (branchPurity (A := A)) {X | X.PosSemidef} := by
  intro X hx
  rcases mass_pos_or_zero hx with hp|hz
  · exact hsSq_continuous.continuousWithinAt.div mass_continuous.continuousWithinAt hp.ne'
  subst X
  obtain ⟨K,_,hK⟩ := purity_budget A
  have ht : Tendsto (fun X : Op A => K * mass X)
      (𝓝[{X | X.PosSemidef}] 0) (𝓝 0) := by
    simpa [mass] using (mass_continuous (A := A)).continuousWithinAt
      (x := 0) (s := {X | X.PosSemidef}) |>.tendsto.const_mul K
  change Tendsto branchPurity _ (𝓝 (branchPurity (0 : Op A)))
  rw [show branchPurity (0 : Op A) = 0 by simp [branchPurity,mass]]
  exact squeeze_zero' (Eventually.mono self_mem_nhdsWithin (fun _ h => purity_nonneg h))
    (Eventually.mono self_mem_nhdsWithin (fun _ h => hK _ h)) ht

theorem hsSq_zero {X : Op A} (h : hsSq X = 0) : X = 0 := by
  apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
  exact Complex.ext h
    (Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self X).trace_nonneg).2.symm

end Barrier


