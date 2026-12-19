import Barrier.FilteredShell
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
open TwoD TwoD.B
namespace Barrier.LightCone
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

open Propagation
variable {h : Interaction d} {P U R : Finset S}
variable {b : Bounds} {r a t q j : ℝ}
variable {μ : Micro} {L : ℕ} {periodic : Bool} {loc : S → Point μ L}


open Schatten
variable {Z : ℕ → Finset S} {X : Alg d}


variable {m : ℕ} {ν : Measure ℝ} {f : ℝ → Alg d} {g : ℝ → ℝ}
variable {k : ℝ → ℂ} {H : Alg d}



/-- Keep all terms disjoint from U. -/
def distant (h : Interaction d) (a : ℝ) (U : Finset S) :=
  ∑ i, if Disjoint (h.supp i) U then a • h.term i else 0

def agree (h k : Interaction d) (a : ℝ) (U : Finset S) :=
  a • energy h - distant h a U = a • energy k - distant k a U

theorem distant_influence (hh : ActiveBound b a h) (U : Finset S) (X : Alg d) :
    ‖bracket (distant h a U) X‖ ≤
      (2*b.J₀*b.I₀) * ∑ x ∈ Uᶜ, influence x X := by
  have hj := zero_le_one.trans b.hJ
  let f (i : Fin h.count) (x : S) :=
    if x ∈ h.supp i then 2*b.J₀ * influence x X else 0
  have hnn (i : Fin h.count) (x : S) : 0 ≤ f i x := by
    unfold f
    exact ite_nonneg (mul_nonneg (by positivity) (influence_nn _ _)) le_rfl
  rw [distant,bracket,Matrix.sum_mul,Matrix.mul_sum,← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply le_trans (b := ∑ i, ∑ x ∈ Uᶜ, f i x)
  · refine Finset.sum_le_sum fun i _ => ?_
    split
    · next hd =>
      apply (local_comm_bound (supported_scale (h.localTerm i) a) X).trans
      rw [Finset.mul_sum]
      apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg
        (show h.supp i ⊆ Uᶜ from fun x hx => Finset.mem_compl.mpr (Finset.disjoint_left.mp hd hx))
        (fun x _ _ => hnn i x))
      refine Finset.sum_le_sum fun x hx => ?_
      unfold f
      rw [ite_eq_left hx]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hh.2 i).2 (by norm_num))
        (influence_nn _ _)
    simpa using Finset.sum_nonneg (s := Uᶜ) (fun x _ => hnn i x)
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  unfold f
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  change (incidence h x : ℝ) * _ ≤ _
  rw [mul_left_comm]
  have hi := influence_nn x X
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hh.1 x).2) hi) (by positivity)).trans_eq (by ring)

theorem difference_influence {k : Interaction d} (hh : ActiveBound b a h)
    (hk : ActiveBound b a k) (he : agree h k a U) (X : Alg d) :
    ‖bracket (a • energy h - a • energy k) X‖ ≤
      (4*b.J₀*b.I₀) * ∑ x ∈ Uᶜ, influence x X := by
  have hd : a • energy h - a • energy k = distant h a U - distant k a U := by
    unfold agree at he
    exact sub_eq_sub_iff_sub_eq_sub.mp he
  rw [hd,show bracket (distant h a U - distant k a U) X =
    bracket (distant h a U) X - bracket (distant k a U) X by
      simp only [bracket,sub_mul,mul_sub]; abel]
  exact ((norm_sub_le _ _).trans (add_le_add (distant_influence hh _ _)
    (distant_influence hk _ _))).trans_eq (by ring)

end Barrier.LightCone

