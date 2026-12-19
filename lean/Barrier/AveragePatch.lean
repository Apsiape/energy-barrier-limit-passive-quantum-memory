import Barrier.TouchCharge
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

def averageFactor (b : Bounds) (p : ℝ) (P : Finset S) :=
  Real.exp (4 * siteCost b P * (1/p))

theorem averageFactor_one (b : Bounds) (hp : 1 < p) (P : Finset S) :
    1 ≤ averageFactor b p P := by
  have := siteCost_nn b P
  have := zero_lt_one.trans hp
  exact Real.one_le_exp (by positivity)

theorem average_weighted (hp : 1 < p) (hh : Bounded b β h)
    (hs : 1/p ≤ 1/2) (ht : 1/p ≤ s₀ b) (P : Finset S) (M : Alg d) :
    weighted p (β • energy h) (averageOut P M) ≤
      averageFactor b p P * weighted p (β • energy h) M := by
  have ha := abs_of_pos (one_div_pos.mpr (zero_lt_one.trans hp))
  have hh' := incident_ratios hh P (ha.le.trans ht)
  dsimp only at hh'
  rw [ha] at hh'
  have hb := average_stationary hp hs (inside_support h β Pᶜ) M
  apply (shift_weight hp _ _ _ hh'.2).trans
  have he := hb.trans (shift_weight hp M _ _ hh'.1)
  apply (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le).trans_eq
  rw [mul_assoc,← Real.exp_add,mul_comm,averageFactor,weighted]
  ring_nf

theorem patch_exchange (hp : 1 < p) (hh : Bounded b β h)
    (ht : 1/p ≤ s₀ b) (P : Finset S) (hn : ∀ x ∈ P, d.dim x ≤ n)
    (F : Tests d) (M : Alg d) :
    avoid p (β • energy h) P M ≤
      (n : ℝ)^3 * Real.sqrt P.card * patchCost p F (β • energy h) P M *
        Real.exp (24 * siteCost b P * (1/p)) := by
  have hv (ys zs : List S) (he : P.toList = ys ++ zs) :
      boundary h β P.toList.toFinset +
        boundary (internal h P.toList.toFinset) β zs.toFinset ≤ 2 * siteCost b P := by
    have hz : zs.toFinset ⊆ P := by
      have hl : P.toList.toFinset = P := Finset.toList_toFinset _
      rw [he,List.toFinset_append] at hl
      exact Finset.subset_union_right.trans hl.subset
    rw [Finset.toList_toFinset,two_mul]
    exact add_le_add (boundary_charge hh _)
      ((boundary_charge (internal_bound hh P) _).trans (siteCost_mono b hz))
  have hh' := boundary_on hp hh ht F M P.toList (Finset.nodup_toList _)
    (n := n) (by simpa using hn) hv
  rwa [Finset.toList_toFinset,show 12*(2*siteCost b P)=24*siteCost b P by ring] at hh'

theorem average_deviation (hp : 1 < p) (hh : Bounded b β h)
    (hs : 1/p ≤ 1/2) (ht : 1/p ≤ s₀ b) (P : Finset S) (M : Alg d) :
    weighted p (β • energy h) (M - averageOut P M) ≤
      (1+averageFactor b p P)*avoid p (β • energy h) P M := by
  obtain ⟨Z,hz,hZ⟩ := avoid_min hp (β • energy h) P M
  have he := (weighted_difference hp (β • energy h) (M-Z) (averageOut P (M-Z))).trans
    (add_le_add le_rfl (average_weighted hp hh hs ht P (M-Z)))
  rwa [avg_sub,avg_fixed hz,sub_sub_sub_cancel_right,hZ,← one_add_mul] at he

end Schatten
end Barrier


