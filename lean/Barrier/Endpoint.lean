import Barrier.SourceStep

noncomputable section
open Matrix TwoD Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]

open TwoD.B Schatten
namespace Propagation
variable {d : Sites S} {F X Y : Finset S}
variable {H K J V W U R P T : Alg d}
variable {u v t p c M : ℝ}

open Filter Topology
variable {b C N τ : ℝ} {w : S → ℝ}

variable {a : Bounds} {β : ℝ} {h : Interaction d}


def endpoint (h : Interaction d) (β : ℝ) (X : Finset S) :=
  β • energy h - inside h β Xᶜ

theorem hit_iff (h : Interaction d) (i : Fin h.count) (X : Finset S) :
    i ∈ touching h X ↔ ¬ h.supp i ⊆ Xᶜ := by
  simp only [touching,Finset.mem_biUnion,Finset.mem_filter,Finset.mem_univ,true_and,
    Finset.subset_compl_iff_disjoint_right,Finset.not_disjoint_iff]
  exact exists_congr fun _ => and_comm

theorem endpoint_eq (h : Interaction d) (β : ℝ) (X : Finset S) :
    endpoint h β X = ∑ i ∈ touching h X, β • h.term i := by
  rw [endpoint,inside_eq,energy,Finset.smul_sum,← Finset.sum_sub_distrib]
  have he : touching h X = Finset.univ.filter fun i => ¬h.supp i ⊆ Xᶜ := by
    ext i; simp [hit_iff]
  rw [he,Finset.sum_filter]
  exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp_all

def Separate (h : Interaction d) (X F : Finset S) :=
  ∀ i ∈ touching h X, h.supp i ⊆ Fᶜ

theorem endpoint_support (h : Interaction d) (β : ℝ) (hs : Separate h X F) :
    Supported d Fᶜ (endpoint h β X) := by
  rw [endpoint_eq,support_iff_miss]
  intro x hx i j
  show _ * _ = _ * _
  rw [Matrix.sum_mul,Matrix.mul_sum]
  exact Finset.sum_congr rfl fun k hk =>
    ((support_iff_miss.mp (h.localTerm k) x (fun e => hx (hs k hk e)) i j).smul_left _).eq

theorem endpoint_herm (h : Interaction d) (β : ℝ) (X : Finset S) :
    (endpoint h β X).IsHermitian :=
  (energy_herm h β).sub (energy_herm (internal h Xᶜ) β)

theorem endpoint_rest {G : Alg d} (hg : Supported d F G) (hx : Disjoint X F)
    (h : Interaction d) (β : ℝ) : Supported d Xᶜ (β • energy h + G - endpoint h β X) := by
  rw [endpoint,show ∀ A B C : Alg d, A+B-(A-C) = C+B by intros; abel]
  exact support_add (inside_support _ _ _)
    (support_mono hg (Finset.subset_compl_iff_disjoint_right.mpr hx.symm))

theorem incidence_sum (ha : ActiveBound a β h) (X : Finset S)
    (r : Fin h.count → ℝ) (e : S → ℝ) (he : ∀ x, 0 ≤ e x)
    (hr : ∀ i x, x ∈ h.supp i → r i ≤ e x) :
    ∑ i ∈ touching h X, r i ≤ a.I₀ * ∑ x ∈ X, e x := by
  let f (i : Fin h.count) (x : S) := if x ∈ h.supp i then e x else 0
  have hf (i : Fin h.count) (x : S) : 0 ≤ f i x := by unfold f; split <;> simp [he]
  apply (Finset.sum_le_sum (s := touching h X) (f := r)
    (g := fun i => ∑ x ∈ X, f i x) (fun i hi => ?_)).trans
  · rw [Finset.sum_comm,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x _
    apply (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun i _ _ => hf i x)).trans
    unfold f
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (ha.1 x).2) (he x)
  obtain ⟨x,hx,hix⟩ := Finset.mem_biUnion.mp hi
  have hit := (Finset.mem_filter.mp hix).2
  apply le_trans _ (Finset.single_le_sum (f := f i) (fun y _ => hf i y) hx)
  simpa [f,hit] using hr i x hit

end Propagation
end Barrier

