import Barrier.RegularPatch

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
variable {U : Finset S}

/- Exponential norm estimate from LaneB/LogSize, DOI 10.5281/zenodo.25365332. -/
theorem herm_exp_bound {X : Op A} (ha : X.IsHermitian) : ‖exp X‖ ≤ Real.exp ‖X‖ := by
  rw [← CFC.real_exp_eq_normedSpace_exp (show IsSelfAdjoint X from ha)]
  refine norm_cfc_le (Real.exp_pos _).le fun t ht => ?_
  rw [Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_exp]
  exact (Real.le_norm_self _).trans (IsometricContinuousFunctionalCalculus.norm_spectrum_le X ht ha)


/-- Remove all scalar terms indexed by the empty support before counting incidence. -/
def centered (h : Interaction d) (β : ℝ) (U : Finset S) :=
  inside h β U - inside h β ∅

theorem centered_herm (h : Interaction d) (β : ℝ) (U : Finset S) :
    (centered h β U).IsHermitian :=
  (energy_herm (internal h U) β).sub (energy_herm (internal h ∅) β)

theorem centered_support (h : Interaction d) (β : ℝ) (U : Finset S) :
    Supported d U (centered h β U) := by
  have he := support_mono (inside_support h β ∅) (Finset.empty_subset U)
  apply support_iff_miss.mpr
  exact fun x hx a b =>
    (support_iff_miss.mp (inside_support h β U) x hx a b).sub_left
      (support_iff_miss.mp he x hx a b)

theorem centered_norm (hh : Bounded b β h) (U : Finset S) :
    ‖centered h β U‖ ≤ (U.card : ℝ) * b.I₀ * b.J₀ := by
  let f (i : Fin h.count) := if h.supp i ⊆ U then β • h.term i else 0
  have he : centered h β U = ∑ i ∈ touching h U, f i := by
    rw [centered,inside_eq,inside_eq,← Finset.sum_sub_distrib]
    rw [← Finset.sum_filter_of_ne (s := Finset.univ) (p := fun i => i ∈ touching h U)]
    · simp only [Finset.filter_mem_eq_inter,Finset.univ_inter]
      refine Finset.sum_congr rfl fun i hi => ?_
      obtain ⟨x,_,hi⟩ := Finset.mem_biUnion.mp hi
      have hn : ¬ h.supp i ⊆ ∅ := fun e => Finset.notMem_empty _ (e (Finset.mem_filter.mp hi).2)
      simp [hn,f]
    · intro i _ hi
      have ho : h.supp i ⊆ U := by
        by_contra hn
        have hm : ¬ h.supp i ⊆ ∅ := fun e => hn (e.trans (Finset.empty_subset U))
        simp [hn,hm] at hi
      have hn : (h.supp i).Nonempty := by
        by_contra! hn
        simp [hn] at hi
      obtain ⟨x,hx⟩ := hn
      exact Finset.mem_biUnion.mpr ⟨x,ho hx,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩⟩
  have hj := zero_le_one.trans b.hJ
  have hf (i : Fin h.count) : ‖f i‖ ≤ b.J₀ := by
    unfold f
    split
    · exact (hh.2 i).2
    · simpa using hj
  rw [he]
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_sum fun i _ => hf i).trans
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast touching_card hh U) hj

end Schatten
end Barrier

