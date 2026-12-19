import Barrier.AverageSchatten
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

open TwoD.B Thermal Thermal.Visible
variable {d : Sites S} {P Q R J : Finset S} {b : Bounds} {β s c : ℝ} {h : Interaction d}
variable {K M N : Alg d} {n : ℕ}

def siteCost (b : Bounds) (P : Finset S) := ((P.card : ℝ) * b.I₀) * b.J₀

theorem siteCost_nn (b : Bounds) (P : Finset S) : 0 ≤ siteCost b P :=
  mul_nonneg (by positivity) (zero_le_one.trans b.hJ)

theorem siteCost_mono (b : Bounds) (hp : P ⊆ Q) : siteCost b P ≤ siteCost b Q := by
  unfold siteCost
  have hj := zero_le_one.trans b.hJ
  gcongr

theorem miss_iff (h : Interaction d) (P : Finset S) (i : Fin h.count) :
    i ∉ touching h P ↔ h.supp i ⊆ Pᶜ := by
  simp only [touching,Finset.mem_biUnion,Finset.mem_filter,Finset.mem_univ,true_and,
    Finset.subset_iff,Finset.mem_compl]
  constructor
  · exact fun h x hx hx' => h ⟨x,hx',hx⟩
  · exact fun h ⟨x,hx,hx'⟩ => h hx' hx

theorem charge_terms (hh : Bounded b β h) (P : Finset S) (Y : Fin h.count → Alg d)
    (hz : ∀ i, i ∉ touching h P → Y i = 0)
    (hy : ∀ i, ‖Y i‖ ≤ b.J₀) : ∑ i, ‖Y i‖ ≤ siteCost b P := by
  rw [← Finset.sum_subset (Finset.subset_univ (touching h P))
    (f := fun i => ‖Y i‖) (fun i _ hi => by rw [hz i hi,norm_zero])]
  apply (Finset.sum_le_sum (fun i _ => hy i)).trans
  rw [Finset.sum_const,nsmul_eq_mul,siteCost]
  apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans b.hJ)
  exact_mod_cast touching_card hh P

theorem boundary_charge (hh : Bounded b β h) (P : Finset S) :
    boundary h β P ≤ siteCost b P := by
  apply charge_terms hh P
  · intro i hi
    have ht := (miss_iff h P i).mp hi
    have hd : Disjoint (h.supp i) P :=
      Finset.disjoint_left.mpr fun x hx => Finset.mem_compl.mp (ht hx)
    simp [cutTerm,hd]
  intro i
  unfold cutTerm
  split_ifs <;> first | exact (hh.2 i).2 | exact norm_zero.le.trans (zero_le_one.trans b.hJ)

def incident (h : Interaction d) (β : ℝ) (P : Finset S) (i : Fin h.count) :=
  if h.supp i ⊆ Pᶜ then 0 else β • h.term i

theorem incident_charge (hh : Bounded b β h) (P : Finset S) :
    ∑ i, ‖incident h β P i‖ ≤ siteCost b P := by
  apply charge_terms hh P
  · intro i hi
    exact ite_eq_left ((miss_iff h P i).mp hi)
  intro i
  unfold incident
  split
  · exact norm_zero.le.trans (zero_le_one.trans b.hJ)
  exact (hh.2 i).2

theorem incident_ratios (hh : Bounded b β h) (P : Finset S) (hs : |s| ≤ s₀ b) :
    let K := β • energy h
    let D := inside h β Pᶜ
    let C := Real.exp (2 * siteCost b P * |s|)
    ‖ratioFlow K D s‖ ≤ C ∧ ‖ratioFlow D K s‖ ≤ C := by
  have he : β • energy h - inside h β Pᶜ = ∑ i, incident h β P i := by
    rw [inside_eq,energy,Finset.smul_sum,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by unfold incident; split_ifs <;> simp
  have hl (i) : Localizes (h.supp i) (incident h β P i) := by
    unfold incident
    split
    · intro; intros; exact Commute.zero_left _
    exact local_scale (term_local h i) _
  obtain ⟨ha,hb⟩ := Barrier.short_change hh (energy_herm (internal h Pᶜ) β)
    _ _ he (fun i => (hh.2 i).1) hl hs
  have ht := incident_charge hh P
  exact ⟨ha.trans (by gcongr),hb.trans (by gcongr)⟩

end Schatten
end Barrier


