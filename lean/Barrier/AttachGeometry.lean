import Barrier.AttachInteraction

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


/-- One location is assigned to none for bookkeeping. No physical neighborhood
will ever include this location's inactive register. -/
def budget (μ : Micro) : Micro := { μ with occupancy := μ.occupancy + 1 }

def place (loc : S → Point μ L) (a : Point μ L) : Option S → Point (budget μ) L
  | none => a
  | some x => loc x

theorem physical_sites (A : Type) [Fintype A] [DecidableEq A] [Nonempty A]
    (hl : LocalBounds μ L periodic loc h) (a : Point μ L) :
    Physical (budget μ) L periodic (place loc a) (terms A h) (here Finset.univ) := by
  refine ⟨⟨fun b => ?_,fun x => ⟨Finset.le_sup (f := (sites A d).dim) (Finset.mem_univ x),?_⟩,
    fun i => ⟨?_,?_⟩⟩,?_,fun i => here_mono (Finset.subset_univ _)⟩
  · let P := @Finset.filter S (fun i => loc i = b) (fun i => Fintype.decidablePiFintype (loc i) b) Finset.univ
    refine le_trans (b := (insert none (here P)).card) (Finset.card_le_card ?_) ?_
    · rintro (_|x) hx
      · exact Finset.mem_insert_self _ _
      exact Finset.mem_insert_of_mem (mem_here.mpr
        (by
          simp only [P,Finset.mem_filter,Finset.mem_univ,true_and]
          exact ((@Finset.mem_filter _ _ (fun i => Fintype.decidablePiFintype
            (place loc a i) b) _ _).mp hx).2))
    rw [Finset.card_insert_of_notMem none_out,card_here]
    exact Nat.succ_le_succ (hl.1 b)
  · cases x with
    | none => rw [incidence_none]; exact Nat.zero_le _
    | some x => rw [incidence_some]; exact (hl.2.1 x).2
  · exact (NonUnitalStarAlgHom.norm_apply_le (liftOp A d) (h.term i)).trans (hl.2.2 i).1
  · change ∀ x ∈ here (h.supp i), ∀ y ∈ here (h.supp i), _
    rintro (_|x) hx (_|y) hy
    · exact (none_out hx).elim
    · exact (none_out hx).elim
    · exact (none_out hy).elim
    exact (hl.2.2 i).2 x (mem_here.mp hx) y (mem_here.mp hy)
  rintro (_|x) hx
  · exact (none_out hx).elim
  exact (hl.2.1 x).1

theorem region_here (periodic : Bool) (loc : S → Point μ L) (a : Point μ L)
    (P : Finset S) (w : ℝ) :
    region periodic (place loc a) (here P) w ∩ here Finset.univ =
      here (region periodic loc P w) := by
  ext x
  cases x with
  | none => simp
  | some x =>
    simp only [Finset.mem_inter,mem_here,Finset.mem_univ,and_true,mem_region]
    constructor
    · rintro ⟨(_|y),hy,hd⟩
      · exact (none_out hy).elim
      exact ⟨y,mem_here.mp hy,hd⟩
    rintro ⟨y,hy,hd⟩
    exact ⟨some y,mem_here.mpr hy,hd⟩

end Ancilla
end Barrier

