import Barrier.WitnessBasis
import Barrier.DepolFloor
import Barrier.MixChannel

noncomputable section
open Matrix TwoD MeasureTheory Set Filter
open scoped Matrix.Norms.L2Operator Classical ComplexOrder MatrixOrder
namespace Barrier.Example
set_option linter.unusedSectionVars false
variable {ι S : Type} [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S]

variable {d : Sites S}

theorem depol_dynamics (hn : Fintype.card (Config d) = 2) {a β : ℝ}
    (ha : 0 < a) (hb : 0 < β) (F : Tests d) :
    Dynamics (timeBath ha F) β 0 F (fun _ => depol (Config d))
      (homogeneous (depol (Config d))) where
  evolves := evolves_const depol_dual
  channels _ _ _ h := depol_cptp hn (sub_nonneg.mpr h)
  compose r s t _ _ _ := homogeneous_comp _ r s t
  integrable _ _ := integrableOn_const (by simp)
  generator := ae_of_all _ fun _ => ⟨depol_frozen hn,zero_stationary hn β⟩
  finite := time_finite ha β F
  floor := ae_of_all _ fun _ => depol_floor hn ha hb F

end Barrier.Example

namespace Barrier
open Example

/-- A single-site, zero-Hamiltonian, depolarizing example for both AtWait targets. -/
theorem Nonvacuity : Nonvacuity_statement := by
  intro D L hD hL β a hb ha
  let m : Micro := ⟨D,2,1,1,1,β,1,hD,le_rfl,hb⟩
  let d : Sites Unit := ⟨fun _ => 2, fun _ => by decide⟩
  let loc : Unit → Point m L := fun _ _ => ⟨0,hL⟩
  have hn : Fintype.card (Config d) = 2 := by
    unfold Config
    rw [Fintype.card_pi]
    simp [Local,d]
  let F := standardTests d
  obtain ⟨V,hV⟩ := identity_dilation (Config d)
  let P := homogeneous (depol (Config d))
  have hd := depol_dynamics hn ha hb F
  have hzero : P 0 0 = 1 := hd.evolves.initial 0 le_rfl
  refine ⟨m,timeBath ha F,d,loc,emptyTerms d,F,fun _ => depol (Config d),P,V,
    rfl,rfl,rfl,rfl,?_,empty_energy d,?_,depol_moves hn,?_,?_⟩
  · refine ⟨fun p => ?_,fun i => ?_,fun i => Fin.elim0 i⟩
    · exact (Finset.card_filter_le _ _).trans (by simp [m])
    · simp [m,d,incidence,emptyTerms]
  · rw [empty_energy]
    exact hd
  · rw [hzero]
    exact hV
  · rw [hzero]
    exact identity_bell (Fintype.equivFinOfCardEq hn).symm

end Barrier


