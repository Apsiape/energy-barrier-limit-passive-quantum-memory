import Barrier.InducedDiscard
noncomputable section
open Matrix TwoD TwoD.B Set MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier.Induced
open Broad
open SquareTrace Schatten
set_option linter.unusedSectionVars false
variable {A B D : Type} [Fintype A] [Fintype B] [Fintype D]
  [DecidableEq A] [DecidableEq B] [DecidableEq D]
variable {ρ σ τ X Y T U V : Op A} {a b c u v s t p q r : ℝ}
variable {f g : ℝ → Op A}

open Block Propagation
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
variable {H η ξ : Alg d} {B₀ : Block.Circuit d} {m : ℝ} {k : ℕ}

open Thermal Thermal.Visible
open scoped ComplexConjugate
variable {I : Type} [Fintype I] {P Q R : Finset S} {z : ℂ}
variable {J K : I → Alg d} {W G L M N : Alg d}

open Example Thermal.Band
variable {Z : Alg d} {F : Finset S}
variable {μ : Micro} {n : ℕ} {loc : S → Point μ n} {periodic : Bool}
variable {ℓ : S → ℕ} {h : Interaction d}

theorem term_supp (h : Interaction d) (F : Finset S) (i : Fin h.count) :
    Supported d F ((internal h F).term i) := by
  change Supported d F (if h.supp i ⊆ F then h.term i else 0)
  split
  · next he => exact support_mono (h.localTerm i) he
  exact zero_support _ _

/-- The inverse-moment estimate uses the opposite physical sign. -/
def terms (h : Interaction d) (F : Finset S) : Interaction (sites d F) where
  count := h.count
  supp i := part F (h.supp i)
  term i := -down F ((internal h F).term i)
  herm i := (((internal h F).herm i).submatrix (extendCfg F)).neg
  localTerm i := by
    have hs := support_down (term_supp h F i) ((internal h F).localTerm i)
    apply support_iff_miss.mpr
    exact fun x hx a b => (support_iff_miss.mp hs x hx a b).neg_left

theorem term_lift (h : Interaction d) (F : Finset S) (i : Fin h.count) :
    up d F ((terms h F).term i) = -((internal h F).term i) := by
  change up d F (-down F ((internal h F).term i)) = _
  rw [map_neg,up_down (term_supp h F i)]

theorem term_bound (h : Interaction d) (F : Finset S) (i : Fin h.count) :
    ‖(terms h F).term i‖ ≤ ‖h.term i‖ := by
  change ‖-down F ((internal h F).term i)‖ ≤ _
  rw [norm_neg]
  apply (norm_down (term_supp h F i)).trans
  change ‖if h.supp i ⊆ F then h.term i else 0‖ ≤ _
  split <;> simp

theorem term_incidence (h : Interaction d) (x : ↥F) :
    incidence (terms h F) x = incidence h x.val := by
  unfold incidence
  change (Finset.univ.filter fun i : Fin h.count => x ∈ part F (h.supp i)).card = _
  congr 1
  ext i
  simp

theorem local_bounds (hh : Physical μ n periodic loc h R) (hf : F ⊆ R) :
    LocalBounds μ n periodic (fun x : ↥F => loc x.val) (terms h F) := by
  refine ⟨fun z => ?_,fun x => ⟨hh.dim _ (hf x.property),?_⟩,fun i =>
    ⟨(term_bound h F i).trans (hh.bounds.2.2 i).1,?_⟩⟩
  · have ho : (Finset.univ.filter fun i => loc i = z).card ≤ μ.occupancy := hh.bounds.1 z
    apply le_trans _ ho
    apply Finset.card_le_card_of_injOn (fun x : ↥F => x.val)
    · exact fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hx).2⟩
    exact Subtype.val_injective.injOn
  · rw [term_incidence]
    exact (hh.bounds.2.1 _).2
  intro x hx y hy
  exact (hh.bounds.2.2 i).2 x.val (mem_part.mp hx) y.val (mem_part.mp hy)

end Barrier.Induced


