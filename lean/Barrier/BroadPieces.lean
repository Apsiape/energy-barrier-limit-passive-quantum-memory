import Barrier.BroadInput
noncomputable section
open Matrix TwoD TwoD.B Set MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier.Broad
open Idle
open Multi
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

open Example
variable {Z : Alg d} {F : Finset S}

theorem extend (hp : 1 < p) (hc : 0 ≤ c)
    (h : Single P Q F (boltz (1/p) H) p c) (M N : Alg d) :
    ∃ Y, Supported d Pᶜ Y ∧ (∀ R, Disjoint F R → Supported d Rᶜ N → Supported d Rᶜ Y) ∧
      weighted p H (M-Y) ≤ (1+c)*avoid p H Q M + c*weighted p H (M-N) := by
  obtain ⟨Z,hz,hZ⟩ := avoid_min hp H Q M
  obtain ⟨Λ,ha,hr,hf,hb⟩ := h (Z-N)
  refine ⟨Λ N,hr _,fun _ hd => ha.preserves hd,?_⟩
  have hu := weighted_difference hp H (M-N) (M-Z)
  rw [sub_sub_sub_cancel_left,hZ] at hu
  change weighted p H (Λ (Z-N)) ≤ c * weighted p H (Z-N) at hb
  rw [map_sub,hf _ hz] at hb
  apply (weighted_triangle hp _ _ Z _).trans
  rw [hZ]
  apply (add_le_add le_rfl (hb.trans (mul_le_mul_of_nonneg_left hu hc))).trans_eq
  ring

variable {ι : Type} {core reach box : ι → Finset S}

theorem piece_bound (hp : 1 < p) (hc : 0 ≤ c) (M : Alg d)
    (E : Finset ι)
    (hd : ∀ i ∈ E, ∀ j ∈ E, i ≠ j → Disjoint (box i) (core j))
    (hl : ∀ i ∈ E, Single (core i) (reach i) (box i) (boltz (1/p) H) p c) :
    ∃ N, (∀ i ∈ E, Supported d (core i)ᶜ N) ∧
      weighted p H (M-N) ≤ (1+c)^E.card * ∑ i ∈ E, avoid p H (reach i) M := by
  classical
  induction E using Finset.induction_on with
  | empty =>
    refine ⟨M,by simp,?_⟩
    simp [Schatten.weighted,sn_zero hp]
  | @insert i E hi ih =>
    have hE := Finset.subset_insert i E
    obtain ⟨N,hN,he⟩ := ih
      (fun j hj l hl => hd j (hE hj) l (hE hl)) (fun j hj => hl j (hE hj))
    obtain ⟨Y,hy,hr,hb⟩ := extend hp hc (hl i (Finset.mem_insert_self _ _)) M N
    refine ⟨Y,?_,?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj'
      · exact hy
      have hne : i ≠ j := fun h => hi (h.symm ▸ hj')
      exact hr _ (hd i (Finset.mem_insert_self _ _) j hj hne) (hN j hj')
    apply hb.trans
    apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left he hc)).trans
    rw [Finset.card_insert_of_notMem hi,pow_succ',Finset.sum_insert hi]
    exact piece_step (one_le_pow₀ (le_add_of_nonneg_right hc)) hc (avoid_nonneg _ _ _ _)
      (Finset.sum_nonneg fun _ _ => avoid_nonneg _ _ _ _)

end Barrier.Broad


