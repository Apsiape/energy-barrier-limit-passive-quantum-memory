import Barrier.InducedList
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

theorem lift_inside (h : Interaction d) (F : Finset S) (β : ℝ) :
    up d F (Schatten.inside (terms h F) β Finset.univ) = -Schatten.inside h β F := by
  rw [inside_eq]
  simp only [Finset.subset_univ,ite_true,map_sum,up_smul]
  change (∑ i : Fin h.count, β • up d F ((terms h F).term i)) = _
  simp only [term_lift,smul_neg,Finset.sum_neg_distrib]
  rw [Schatten.inside,energy,Finset.smul_sum]
  rfl

theorem part_empty {T : Finset S} (ht : T ⊆ F) :
    part F T ⊆ ∅ ↔ T ⊆ ∅ := by
  constructor
  · intro he x hx
    exact False.elim (Finset.notMem_empty _ (he ((mem_part (x := ⟨x,ht hx⟩) (F := F) (P := T)).mpr hx)))
  intro he x hx
  exact False.elim (Finset.notMem_empty _ (he (mem_part.mp hx)))

theorem lift_empty (h : Interaction d) (F : Finset S) (β : ℝ) :
    up d F (Schatten.inside (terms h F) β ∅) = -Schatten.inside h β ∅ := by
  rw [inside_eq,inside_eq,map_sum,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun (i : Fin h.count) _ => ?_
  change up d F (if part F (h.supp i) ⊆ ∅ then β • (terms h F).term i else 0) = _
  rw [apply_ite (up d F),up_smul,term_lift,map_zero]
  by_cases ht : h.supp i ⊆ F
  · by_cases he : h.supp i ⊆ ∅ <;> simp only [part_empty ht,internal,ht,he,ite_true,ite_false,smul_neg,neg_zero]
  have hn : ¬ h.supp i ⊆ ∅ := fun he => ht (he.trans (Finset.empty_subset _))
  simp [internal,ht,hn]

theorem centered_sign (h : Interaction d) (F : Finset S) (β : ℝ) :
    up d F (centered (terms h F) β Finset.univ) = -centered h β F := by
  rw [centered,map_sub,lift_inside,lift_empty,centered]
  abel

theorem lift_weight (h : Interaction d) (F : Finset S) (β s : ℝ) :
    up d F (flow (centered (terms h F) β Finset.univ) s) = boltz s (centered h β F) := by
  rw [flow_real,← boltz_map,centered_sign]
  simp [boltz]

end Barrier.Induced


