import Barrier.AttachPower

noncomputable section
open Matrix TwoD Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]

open TwoD.B Schatten
namespace Ancilla
variable {d : Sites S} {P Q : Finset S} {h : Interaction d}
variable {μ : Micro} {L : ℕ} {periodic : Bool} {loc : S → Point μ L}
variable [Nonempty A]

variable {p s β v : ℝ} {m : ℕ}


@[simp] theorem here_subset : here P ⊆ here Q ↔ P ⊆ Q :=
  ⟨fun he _x hx => mem_here.mp (he (mem_here.mpr hx)),here_mono⟩

@[simp] theorem here_disjoint : Disjoint (here P) (here Q) ↔ Disjoint P Q := by
  simp only [Finset.disjoint_left]
  constructor
  · exact fun h x hx hy => h (mem_here.mpr hx) (mem_here.mpr hy)
  rintro h (_|x) hx hy
  · exact none_out hx
  exact h (mem_here.mp hx) (mem_here.mp hy)

theorem lift_real (A : Type) [Fintype A] [DecidableEq A] [Nonempty A]
    (d : Sites S) (b : ℝ) (X : Alg d) : liftOp A d (b • X) = b • liftOp A d X := by
  rw [← Complex.coe_smul,map_smul,Complex.coe_smul]

theorem cut_term (A : Type) [Fintype A] [DecidableEq A] [Nonempty A]
    (h : Interaction d) (β : ℝ) (P : Finset S) (i : Fin h.count) :
    cutTerm (terms A h) β (here P) i = liftOp A d (cutTerm h β P i) := by
  by_cases hs : h.supp i ⊆ P
  · simp [cutTerm,terms,hs]
  by_cases hd : Disjoint (h.supp i) P <;> simp [cutTerm,terms,hs,hd,lift_real]

theorem boundary_le (A : Type) [Fintype A] [DecidableEq A] [Nonempty A]
    (h : Interaction d) (β : ℝ) (P : Finset S) :
    boundary (terms A h) β (here P) ≤ boundary h β P := by
  refine Finset.sum_le_sum fun i _ => ?_
  erw [cut_term A h β P i]
  exact NonUnitalStarAlgHom.norm_apply_le _ _

theorem inner_le (A : Type) [Fintype A] [DecidableEq A] [Nonempty A]
    (h : Interaction d) (β : ℝ) (P Q : Finset S) :
    boundary (internal (terms A h) (here P)) β (here Q) ≤ boundary (internal h P) β Q := by
  refine Finset.sum_le_sum fun i _ => ?_
  have he : cutTerm (internal (terms A h) (here P)) β (here Q) i =
      liftOp A d (cutTerm (internal h P) β Q i) := by
    by_cases hs : h.supp i ⊆ Q
    · simp [cutTerm,internal,terms,hs]
    by_cases hd : Disjoint (h.supp i) Q
    · simp [cutTerm,internal,terms,hd]
    by_cases hp : h.supp i ⊆ P <;> simp [cutTerm,internal,terms,hs,hd,hp,lift_real]
  erw [he]
  exact NonUnitalStarAlgHom.norm_apply_le _ _

@[simp] theorem here_list (xs : List S) : (xs.map some).toFinset = here xs.toFinset := by
  ext x
  cases x <;> simp

theorem split_list {xs : List S} {ys zs : List (Option S)}
    (he : xs.map some = ys ++ zs) :
    ∃ u v, xs = u ++ v ∧ ys = u.map some ∧ zs = v.map some := by
  induction ys generalizing xs with
  | nil => exact ⟨[],xs,rfl,rfl,he.symm⟩
  | cons y ys ih =>
    cases xs with
    | nil => simp at he
    | cons x xs =>
      obtain ⟨rfl,hh⟩ := List.cons.inj he
      obtain ⟨u,v,rfl,rfl,rfl⟩ := ih hh
      exact ⟨x::u,v,rfl,rfl,rfl⟩

theorem boundary_lift (A : Type) [Fintype A] [DecidableEq A] [Nonempty A]
    {xs : List S} (hv : ∀ ys zs : List S, xs = ys ++ zs →
      boundary h β xs.toFinset + boundary (internal h xs.toFinset) β zs.toFinset ≤ v)
    (ys zs : List (Option S)) (he : xs.map some = ys ++ zs) :
    boundary (terms A h) β (xs.map some).toFinset +
      boundary (internal (terms A h) (xs.map some).toFinset) β zs.toFinset ≤ v := by
  obtain ⟨i,j,hij,_,rfl⟩ := split_list he
  rw [here_list,here_list]
  exact (add_le_add (boundary_le A h β _) (inner_le A h β _ _)).trans (hv i j hij)

end Ancilla
end Barrier

